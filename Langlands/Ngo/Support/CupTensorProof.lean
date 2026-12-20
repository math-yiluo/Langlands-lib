import Langlands.Ngo.Support.CupTensor
import Langlands.Ngo.Support.CupKunnethProof
import Langlands.Ngo.Support.CupScalarProof

/-! # Linearization of the Künneth expansion -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.CategoryTheory
open scoped TensorProduct

universe u v

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

namespace CupTensor

variable {F A B C : Type*} [Field F] [Ring A] [Ring B] [Ring C]
  [Algebra F A] [Algebra F B] [Algebra F C]
  {I : Type*} [Fintype I]

/-- A finite coordinate system on `A` gives `B`-valued coordinates on `A ⊗[F] B`. -/
lemma tensorSum (B : Type*) [AddCommGroup B] [Module F B] (b : I → A)
    (hb : Function.Bijective (fun c : I → F => ∑ i, c i • b i)) :
    Function.Bijective (fun y : I → B => ∑ i, b i ⊗ₜ[F] y i) := by
  classical
  let l : (I → F) →ₗ[F] A :=
    { toFun := fun c => ∑ i, c i • b i
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, mul_smul] }
  let a := LinearEquiv.ofBijective l hb
  let e := (TensorProduct.piScalarRight F F B I).symm ≪≫ₗ
    TensorProduct.comm F B (I → F) ≪≫ₗ TensorProduct.congr a (LinearEquiv.refl F B)
  have ha (i : I) : a (Pi.single i 1) = b i := by
    change (∑ j, (Pi.single i (1 : F) : I → F) j • b j) = b i
    simp [Pi.single_apply]
  have he : (fun y : I → B => ∑ i, b i ⊗ₜ[F] y i) = e := by
    funext y
    conv => rhs; arg 2; rw [← Finset.univ_sum_single y]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [e, LinearEquiv.trans_apply, TensorProduct.piScalarRight_symm_single,
      TensorProduct.comm_tmul, TensorProduct.congr_tmul, ha, LinearEquiv.refl_apply]
  rw [he]
  exact e.bijective

variable (p : A →ₐ[F] C) (q : B →ₐ[F] C)

/-- The linear map induced by the ordered product of the two images in `C`. -/
def external : A ⊗[F] B →ₗ[F] C :=
  TensorProduct.lift (LinearMap.mk₂ F (fun x y => p x * q y)
    (by intros; rw [map_add, add_mul]) (by intros; rw [map_smul, smul_mul_assoc])
    (by intros; rw [map_add, mul_add]) (by intros; rw [map_smul, mul_smul_comm]))

lemma external_tmul (x : A) (y : B) : external p q (x ⊗ₜ[F] y) = p x * q y := rfl

/-- Test bijectivity of the external product after a finite coordinate expansion. -/
lemma external_iff (b : I → A)
    (hb : Function.Bijective (fun c : I → F => ∑ i, c i • b i)) :
    Function.Bijective (external p q) ↔
      Function.Bijective (fun y : I → B => ∑ i, p (b i) * q (y i)) := by
  rw [← Function.Bijective.of_comp_iff (external p q) (tensorSum B b hb)]
  simp only [Function.comp_def, map_sum, external_tmul]

lemma bijective_external (b : I → A)
    (hb : Function.Bijective (fun c : I → F => ∑ i, b i * algebraMap F A (c i)))
    (h : Function.Bijective (fun y : I → B => ∑ i, p (b i) * q (y i))) :
    Function.Bijective (external p q) := by
  refine (external_iff p q b ?_).mpr h
  simpa only [Algebra.smul_def, Algebra.commutes] using hb

lemma arbitraryBasis (h : Function.Bijective (external p q)) (b : Module.Basis I F A) :
    Function.Bijective (fun y : I → B => ∑ i, p (b i) * q (y i)) := by
  refine (external_iff p q b ?_).mp h
  simpa only [Module.Basis.equivFun_symm_apply] using
    (show Function.Bijective (fun c => b.equivFun.symm c) from b.equivFun.symm.bijective)

end CupTensor

set_option maxHeartbeats 900000 in
theorem cupTensor : CupTensorStatement.{u,v} := by
  intro ℓ _ K _ _ _ _ X _ Y Z _ _ _ _ _ _ p q h _ _ _ hX hY hZ
  let P : cupRing ℓ X →ₐ[PadicAlgCl ℓ] cupRing ℓ Z :=
    { cupPullback ℓ p with
      commutes' := fun c => by
        rw [hX, hZ]
        exact ((cupScalar_properties ℓ K c).1 X).2 Z p }
  let Q : cupRing ℓ Y →ₐ[PadicAlgCl ℓ] cupRing ℓ Z :=
    { cupPullback ℓ q with
      commutes' := fun c => by
        rw [hY, hZ]
        exact ((cupScalar_properties ℓ K c).1 Y).2 Z q }
  have he : Function.Bijective (CupTensor.external P Q) := by
    obtain ⟨I, _, d, x, hx, hy⟩ := cupKunneth ℓ K X
    refine CupTensor.bijective_external P Q
      (fun j => ShiftedEnd.incl _ (d j) (x j)) ?_ (hy Y Z p q h)
    rw [hX]
    exact hx
  refine ⟨⟨LinearEquiv.ofBijective _ he, fun x y => rfl⟩, ?_⟩
  intro I _ b
  exact CupTensor.arbitraryBasis P Q he b

end Langlands.Ngo.Support
