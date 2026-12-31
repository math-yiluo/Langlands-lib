import Langlands.Representation.CuspidalInduction.Radial
/-! Apartment charts and equality in the triangle inequality for longer segments. -/
noncomputable section
namespace CuspidalInduction
open Filter Topology AffineMap
universe u v w
variable {T : Type v} [MetricSpace T] {line : T → T → ℝ → T}
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Contracting (line : T → T → ℝ → T) : Prop :=
  ∀ o x z : T, ∀ t ∈ Set.Icc (0:ℝ) 1, dist (line o x t) (line o z t) ≤ t * dist x z

structure FlatChart (line : T → T → ℝ → T) (E : Type w)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : E → T
  metric : ∀ a b, dist (f a) (f b) = dist a b
  straight : ∀ a b, ∀ t ∈ Set.Icc (0:ℝ) 1, line (f a) (f b) t = f (lineMap a b t)

theorem Contracting.extend (contract : Contracting line) {x o y : T}
    {t : ℝ} (pos : 0 < t) (hi : t ≤ 1)
    (short : dist (line o x t) (line o y t) = t * dist x o + t * dist o y) :
    dist x y = dist x o + dist o y := by
  refine le_antisymm (dist_triangle _ _ _) ((mul_le_mul_iff_right₀ pos).mp ?_)
  rw [mul_add,← short]
  exact contract _ _ _ t ⟨pos.le,hi⟩

end CuspidalInduction
