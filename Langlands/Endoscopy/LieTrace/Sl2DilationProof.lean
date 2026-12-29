import Langlands.Endoscopy.LieTrace.Sl2Dilation
import Langlands.Endoscopy.LieTrace.Sl2CharacterProof
import Langlands.GroupScheme.Lie.DualCommutator

/-! # From convolution scaling to a rational conjugation -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.Lie
open AffineCoordinates Weighted.RationalLie WithConv
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
universe u

namespace Sl2Weights

section Conjugation

variable {R : CommRingCat.{u}} (G : GroupScheme (Spec R)) [IsAffineHom G.X.hom]
  {A : Type u} [CommRing A] [Algebra R A]

private local instance : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom

private theorem tangent_conv (x : Additive (lieKernel G A)) :
    hopfConv G x.toMul.val = 1 + (TrivSqZeroExt.inr (1 : A) : DualNumber A) •
      AlgHom.convPostcomp (TrivSqZeroExt.inlAlgHom R A A)
        (kernelCounitDerivationLinearEquiv G x).val := by
  have e := hopfConv_affineMap_lieKernel G (AlgHom.id R (DualNumber A)) x.toMul
  rw [affineMap_id] at e
  rw [e]
  congr 1
  apply WithConv.ext
  apply LinearMap.ext
  intro b
  change TrivSqZeroExt.inr _ = (TrivSqZeroExt.inr (1 : A) : DualNumber A) *
    TrivSqZeroExt.inl ((kernelCounitDerivationLinearEquiv G x).val.ofConv b)
  rw [mul_comm, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]
  rfl

private theorem conjugate_of_conv (g : AffinePoints G A) (x y : Additive (lieKernel G A))
    (h : hopfConv G g * (kernelCounitDerivationLinearEquiv G x).val =
      (kernelCounitDerivationLinearEquiv G y).val * hopfConv G g) :
    GroupScheme.adjoint G A g x = y := by
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [adjoint_val, mul_inv_eq_iff_eq_mul]
  apply hopfConv_injective G
  let i := TrivSqZeroExt.inlAlgHom R A A
  have hc : hopfConv G (constant G g) = AlgHom.convPostcomp i (hopfConv G g) :=
    hopfConv_affineMap G i g
  rw [hopfConv_mul, hopfConv_mul, tangent_conv, tangent_conv, hc, mul_add, add_mul,
    mul_one, one_mul, mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul, h]

end Conjugation

private theorem map_triple {k : Type*} [Field k] {V W : Type*}
    [LieRing V] [LieAlgebra k V] [LieRing W] [LieAlgebra k W]
    (e : V ≃ₗ⁅k⁆ W) {h z f : V} (ht : IsSl2Triple h z f) :
    IsSl2Triple (e h) (e z) (e f) where
  h_ne_zero := (map_ne_zero_iff e e.injective).mpr ht.h_ne_zero
  lie_e_f := by rw [← e.map_lie, ht.lie_e_f]
  lie_h_e_nsmul := by rw [← e.map_lie, ht.lie_h_e_nsmul, map_nsmul]
  lie_h_f_nsmul := by rw [← e.map_lie, ht.lie_h_f_nsmul, map_neg, map_nsmul]

end Sl2Weights

open Sl2Weights in
theorem sl2Dilation : Sl2DilationStatement.{u} := by
  intro F _ _ G _ h z f ht t
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let e := kernelCounitDerivationLieEquiv G (A := F)
  obtain ⟨χ, hχ⟩ := sl2Character (map_triple e ht) t
  let a : AffinePoints G F :=
    pointEquiv G (CommAlgCat.of F F) (CommAlgCat.ofHom χ)
  have ha : hopfConv G a = toConv χ.toLinearMap := by
    simp only [hopfConv, a, Equiv.symm_apply_apply]
    rfl
  obtain ⟨g, hg⟩ := (AffineWeil.sectionsCoeffEquiv F G).surjective a
  refine ⟨g, fun x m hx => ?_⟩
  change GroupScheme.adjoint G F (AffineWeil.sectionsCoeffEquiv F G g) x = _
  rw [hg]
  apply conjugate_of_conv
  rw [ha]
  change toConv χ.toLinearMap * (e x).val = (e (t.val ^ m • x)).val * toConv χ.toLinearMap
  rw [map_smul]
  have he : ⁅e h, e x⁆ = (m : F) • e x := by rw [← e.map_lie, hx, map_smul]
  rw [hχ _ _ he]
  exact (smul_mul_assoc _ (e x).val _).symm

end Langlands.Endoscopy.LieTrace
