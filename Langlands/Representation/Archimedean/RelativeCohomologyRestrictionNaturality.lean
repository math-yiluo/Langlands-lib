import Langlands.Representation.Archimedean.RelativeCohomologyRestriction

/-! # Naturality of relative cohomology restriction in the coefficients -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K K' L L' V W : Type*} [Group K] [Group K'] [LieRing L] [LieRing L']
  [LieAlgebra ℂ L] [LieAlgebra ℂ L']
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : HarishChandraPair K L} {Q : HarishChandraPair K' L'}
  (f : P.RelativePairHom Q)
  {ρV : Representation ℂ K' V} {πV : L' →ₗ⁅ℂ⁆ Module.End ℂ V}
  {ρW : Representation ℂ K' W} {πW : L' →ₗ⁅ℂ⁆ Module.End ℂ W}

/-- A coefficient intertwiner restricts along a morphism of relative pairs. -/
def restrictCoefficientIntertwiner (a : coefficientIntertwiners ρV πV ρW πW) :
    coefficientIntertwiners (ρV.comp f.groupHom) (πV.comp f.lieHom)
      (ρW.comp f.groupHom) (πW.comp f.lieHom) :=
  ⟨a.1, mem_coefficientIntertwiners.mpr
    ⟨fun k => (mem_coefficientIntertwiners.mp a.2).1 (f.groupHom k),
     fun X => (mem_coefficientIntertwiners.mp a.2).2 (f.lieHom X)⟩⟩

/-- Restriction on the pair commutes with the maps on relative cohomology
induced by coefficient intertwiners. -/
theorem cohomologyPullback_natural (a : coefficientIntertwiners ρV πV ρW πW) (q : ℕ) :
    (cohomologyPullback f (fun _ => rfl) (fun _ => rfl) q).comp (Q.cohomologyMap a q) =
      (P.cohomologyMap (restrictCoefficientIntertwiner f a) q).comp
        (cohomologyPullback f (fun _ => rfl) (fun _ => rfl) q) := by
  apply LinearMap.ext
  intro c
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

end Langlands.Archimedean.HarishChandraPair
