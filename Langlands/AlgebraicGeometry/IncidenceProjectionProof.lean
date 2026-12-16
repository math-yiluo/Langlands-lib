import Langlands.AlgebraicGeometry.FlatCodimensionProof
import Langlands.AlgebraicGeometry.IntegralCoheightProof
import WeilConjectures.AlgebraicGeometry.FiberDimension

/-! # Projecting a coheight bound from a fibre -/

open AlgebraicGeometry CategoryTheory Order
open scoped ENat

universe u

namespace Langlands.AlgebraicGeometry

/-- Incidence bounds tested by flat evaluation lose at most the relative
dimension of the smooth projection. -/
theorem incidenceProjection : IncidenceProjectionStatement.{u} := by
  intro A Z C _ n p _ q c T J g _ e _ x z
  have hι : StrictMono (q.fiberι c) := by
    intro a b hab
    simpa only [lt_iff_le_not_ge, Scheme.le_iff_specializes,
      (q.fiberι c).isEmbedding.isInducing.specializes_iff] using hab
  have h₁ : coheight (e x) ≤ coheight z := calc
    coheight (e x) ≤ coheight x := (flatCodimension T J e).1 x
    _ ≤ coheight (g x) := integralCoheight T (q.fiber c) g x
    _ ≤ coheight z := coheight_le_coheight_apply_of_strictMono _ hι (g x)
  have h₂ : coheight z ≤ coheight (p z) + (n : ℕ∞) := by
    have : Smooth p := SmoothOfRelativeDimension.smooth n p
    apply WithBot.coe_le_coe.mp
    rw [WithBot.coe_add, WithBot.coe_natCast]
    exact (p.coheight_le_coheight_add_topologicalKrullDim z).trans
      (add_le_add le_rfl (p.topologicalKrullDim_preimage_singleton_le_of_smooth n (p z)))
  refine ⟨h₁, h₂, fun d hd ↦ ?_⟩
  exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top n)).mp (hd.trans (h₁.trans h₂))

end Langlands.AlgebraicGeometry
