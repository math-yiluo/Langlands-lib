import Langlands.Representation.RealReductive.CosetProjection
import Langlands.Representation.RealReductive.HarishChandraTranslationExactness

/-! # Identity coset projections under translation -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical TensorProduct
namespace Langlands.RealReductive.GKModule
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w i j
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {I : Type i} [Group I] [Fintype I]
  {X : GKModule.{u,v,w} R} {p : R.maximalCompact →* I} {s : I → R.maximalCompact}
  {P : Module.End ℂ X.Space}

namespace IsCosetProjection
variable (hP : X.IsCosetProjection p s P) (F : GKModule.{u,v,j} R)

include hP in
/-- The diagonal compact and Lie actions admit the coset projection on the
first factor, without any condition on the second factor. -/
theorem rTensor : (X.tensor F).IsCosetProjection p s (P.rTensor F.Space) := by
  obtain ⟨hs,hi,hk,hl,hz,ha⟩ := hP
  refine ⟨hs, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp only [LinearMap.rTensor_tmul, hi]
    | add x y h₁ h₂ => simp only [map_add, h₁, h₂]
  · intro k he x
    change P.rTensor F.Space (tensorKRepresentation X.compactAction F.compactAction k x) =
      tensorKRepresentation X.compactAction F.compactAction k (P.rTensor F.Space x)
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp only [tensorKRepresentation_tmul, LinearMap.rTensor_tmul, hk k he]
    | add x y h₁ h₂ => simp only [map_add, h₁, h₂]
  · intro Z x
    change P.rTensor F.Space (tensorLieAction X.lieAction F.lieAction Z x) =
      tensorLieAction X.lieAction F.lieAction Z (P.rTensor F.Space x)
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp only [tensorLieAction_tmul, LinearMap.rTensor_tmul, map_add, hl]
    | add x y h₁ h₂ => simp only [map_add, h₁, h₂]
  · intro k he x
    change P.rTensor F.Space (tensorKRepresentation X.compactAction F.compactAction k
      (P.rTensor F.Space x)) = 0
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp only [tensorKRepresentation_tmul, LinearMap.rTensor_tmul, hz k he,
        TensorProduct.zero_tmul]
    | add x y h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
  · intro x
    induction x using TensorProduct.inductionOn with
    | add x y h₁ h₂ => rw [map_add,h₁,h₂]
    | tmul x y =>
      have h (k : R.maximalCompact) : F.compactAction k (F.compactAction k⁻¹ y) = y := by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      rw [cosetSum_apply]
      have hx := ha x
      rw [cosetSum_apply] at hx
      simp only [GKModule.tensor, tensorKRepresentation_tmul, LinearMap.rTensor_tmul, h,
        ← TensorProduct.sum_tmul, hx]

variable (χ : R.envelopingCenter → ℂ) (hR : R.IsInnerType)

/-- Restrict the coset projection using only its Lie equivariance. -/
def blockMap (hP : X.IsCosetProjection p s P) :
    Module.End ℂ (X.generalizedCentralBlock χ hR).Space :=
  generalizedEigenspaceMap χ P
    (fun z => lift_apply_map_of_intertwines _ _ P hP.2.2.2.1 z.val)

include hP in
theorem block : (X.generalizedCentralBlock χ hR).IsCosetProjection p s (hP.blockMap χ hR) := by
  refine ⟨hP.1, fun x => Subtype.ext (hP.2.1 x.val),
    fun k he x => Subtype.ext (hP.2.2.1 k he x.val),
    fun Z x => Subtype.ext (hP.2.2.2.1 Z x.val),
    fun k he x => Subtype.ext (hP.2.2.2.2.1 k he x.val), ?_⟩
  intro x
  apply Subtype.ext
  rw [cosetSum_apply, Submodule.coe_sum]
  exact (X.cosetSum_apply (Y := X) s P x.val).symm.trans (hP.2.2.2.2.2 x.val)

/-- The identity coset projection of the translated module. -/
def translationMap (hP : X.IsCosetProjection p s P) : Module.End ℂ (X.translation F χ hR).Space :=
  (hP.rTensor F).blockMap χ hR

include hP in
theorem translationMap_apply (x : (X.translation F χ hR).Space) :
    (hP.translationMap F χ hR x).val = P.rTensor F.Space x.val := rfl

include hP in
/-- Translating the whole module preserves the coset resolution of the identity. -/
theorem translation : (X.translation F χ hR).IsCosetProjection p s (hP.translationMap F χ hR) :=
  (hP.rTensor F).block χ hR

end IsCosetProjection
end Langlands.RealReductive.GKModule
