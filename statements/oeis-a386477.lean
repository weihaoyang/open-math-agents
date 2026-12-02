import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.Clopen

/-!
# A386477, Conjecture 2: regions formed by regular hexagrams

Source: https://oeis.org/A386477
Related discussion: https://arxiv.org/html/2511.15864v3#S14.SS3
-/

namespace OMA.S_oeis_a386477

noncomputable section

/-- Each hexagram can have its own center, positive circumradius, and rotation. -/
structure RegularHexagram where
  center : ℂ
  radius : ℝ
  radius_pos : 0 < radius
  rotation : ℝ

def RegularHexagram.vertex (h : RegularHexagram) (i : ℕ) : ℂ :=
  h.center + (h.radius : ℂ) *
    Complex.exp ((↑(h.rotation + (i : ℝ) * Real.pi / 3) : ℂ) * Complex.I)

/-- Joining every other vertex traces the boundaries of the two triangles. -/
def RegularHexagram.trace (h : RegularHexagram) : Set ℂ :=
  ⋃ i : Fin 6, segment ℝ (h.vertex i.val) (h.vertex ((i.val + 2) % 6))

/-- Count all components of the complement of the cuts, including the exterior.
Extended cardinality keeps the upper-bound claim meaningful even without assuming finiteness. -/
def regionCount {n : ℕ} (hexagrams : Fin n → RegularHexagram) : ℕ∞ :=
  ENat.card (ConnectedComponents (↥((⋃ i : Fin n, (hexagrams i).trace)ᶜ : Set ℂ)))

theorem main :
    ∀ n : ℕ, IsGreatest (Set.range (@regionCount n))
      ((if n = 0 then 1 else 2 * (6 * n ^ 2 + 1 - 3 * n) : ℕ) : ℕ∞) := by
  sorry

end

end OMA.S_oeis_a386477
