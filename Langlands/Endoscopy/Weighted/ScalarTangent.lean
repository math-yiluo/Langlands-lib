import Langlands.Endoscopy.Weighted.ScalarClasses

/-! # Transport of geometric Lie vectors under scalar extension -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.GeometricLie
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme RationalLie
open scoped CategoryTheory.MonObj RationalLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000

variable {F E K L : Type u} [Field F] [Field E] [Field K] [Field L]
    [Algebra F E] [Algebra F K] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    {M : GroupScheme (Spec (CommRingCat.of F))}
    {N : GroupScheme (Spec (CommRingCat.of E))}

local notation "bc" => GroupScheme.baseChange (algebraBaseMap F E)
local notation "ME" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F E)) M

/-- Transport a tangent vector over a coefficient field through a morphism
from the scalar extension of the group. -/
def scalarTangent (i : (bc).obj M ⟶ N) (j : K →ₐ[F] L) (x : lieKernel M K) : lieKernel N L := by
  let y : lieKernel M L := lieKernelMap M j x
  let z : lieKernel ME L := (Lie.kernelBaseChangeEquiv F E M L).symm y
  exact Lie.targetMap (R := CommRingCat.of E) (G := ME) (H := N) i L z

namespace scalarTangent

variable (j : K →ₐ[F] L)

private theorem target_comp {A B C : GroupScheme (Spec (CommRingCat.of E))}
    (f : A ⟶ B) (g : B ⟶ C) (x : lieKernel A L) :
    Lie.targetMap (f ≫ g) L x = Lie.targetMap g L (Lie.targetMap f L x) := by
  apply Subtype.ext
  change x.val ≫ (f ≫ g).hom.hom = (x.val ≫ f.hom.hom) ≫ g.hom.hom
  rw [Grp.comp_hom_hom, Category.assoc]

/-- Transport respects a commuting square of group homomorphisms. -/
theorem target (i : (bc).obj M ⟶ N) {T : GroupScheme (Spec (CommRingCat.of F))}
    {T' : GroupScheme (Spec (CommRingCat.of E))} (t : (bc).obj T ⟶ T')
    (f : T ⟶ M) (f' : T' ⟶ N) (h : (bc).map f ≫ i = t ≫ f') (x : lieKernel T K) :
    scalarTangent (M := M) (N := N) i j (Lie.targetMap f K x) =
      Lie.targetMap f' L (scalarTangent (M := T) (N := T') t j x) := by
  simp only [scalarTangent]
  rw [lieKernelMap_target, ← target_comp, ← h, target_comp]
  congr 1
  apply (Lie.kernelBaseChangeEquiv F E M L).injective
  rw [MulEquiv.apply_symm_apply, Lie.kernelBaseChangeEquiv_target, MulEquiv.apply_symm_apply]

variable [IsAffineHom M.X.hom] [IsAffineHom N.X.hom]
private local instance : IsAffineHom (ME).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F E))
  infer_instance

/-- Transport sends an adjoint translate to an adjoint translate. -/
theorem adjoint (i : (bc).obj M ⟶ N) (g : Points K M) (x : Additive (lieKernel M K)) :
    ∃ a : Points L N, GroupScheme.adjoint N L a
      (Additive.ofMul (scalarTangent (M := M) (N := N) i j x.toMul)) =
      Additive.ofMul (scalarTangent (M := M) (N := N) i j (GroupScheme.adjoint M K g x).toMul) := by
  let a := (Lie.affineBaseChangeEquiv F E M L).symm (Lie.affineMap M j g)
  refine ⟨a ≫ i.hom.hom, ?_⟩
  let B := Lie.kernelBaseChangeLinearEquiv F E M L
  change GroupScheme.adjoint N L _ (Lie.targetMapLinear i L (B.symm (lieKernelMapLinear M j x))) =
    Lie.targetMapLinear i L (B.symm (lieKernelMapLinear M j (GroupScheme.adjoint M K g x)))
  rw [← lieKernelHomLinear_adjoint, adjoint_naturality]
  apply congrArg (Lie.targetMapLinear i L)
  apply B.injective
  unfold B a
  rw [Lie.kernelBaseChangeLinearEquiv_adjoint, MulEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

private theorem extend_kernel (x : Space M) :
    (Lie.kernelBaseChangeEquiv F E M L).symm (extend L M x).val.toMul =
      (extend L ME (Additive.ofMul (Lie.kernelFieldExtension (K := E) M x.toMul))).val.toMul := by
  apply (Lie.kernelBaseChangeEquiv F E M L).injective
  rw [MulEquiv.apply_symm_apply]
  apply Additive.ofMul.injective
  change (extend L M x).val = Lie.kernelBaseChangeLinearEquiv F E M L
    (lieKernelMapLinear ME (Algebra.ofId E L) (Additive.ofMul (Lie.kernelFieldExtension M x.toMul)))
  rw [Lie.kernelBaseChangeLinearEquiv_naturality]
  have he : Lie.kernelBaseChangeLinearEquiv F E M E
        (Additive.ofMul (Lie.kernelFieldExtension (K := E) M x.toMul)) = (extend E M x).val :=
    congrArg Additive.ofMul ((Lie.kernelBaseChangeEquiv F E M E).apply_symm_apply _)
  rw [he, extend_tower]

/-- On the image of rational vectors the transport is induced by `scalarLie`. -/
theorem rational (e : (bc).obj M ≅ N) (x : Space M) :
    scalarTangent e.hom j (extend K M x).val.toMul = (extend L N (scalarLie e x)).val.toMul := by
  simp only [scalarTangent]
  have hx := congrArg Additive.toMul (extend_tower L M j x)
  change lieKernelMap M j (extend K M x).val.toMul = (extend L M x).val.toMul at hx
  rw [hx, extend_kernel]
  exact (lieKernelMap_target e.hom (Algebra.ofId E L) (Lie.kernelFieldExtension M x.toMul)).symm

end scalarTangent
end Langlands.Endoscopy.Weighted.GeometricLie
