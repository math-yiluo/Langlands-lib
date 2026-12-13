import Langlands.Algebra.PTorsionHopf.PrimitiveGeneration
import Langlands.Geometry.FormalGroup.DieudonneCovectorVerschiebungKernel
import Langlands.GroupScheme.Cartier.FiniteDualAlgebra
import Mathlib.RingTheory.Ideal.Cotangent

/-! # Primitive elements and the cotangent space of the Cartier dual -/

noncomputable section

open WithConv Coalgebra

namespace Langlands.DieudonneCovectors

open Langlands.Algebra.PTorsionHopf GroupScheme.Cartier.FiniteDual

variable (k : Type*) [Field k] (A : Type*) [CommRing A] [Bialgebra k A] [IsCocomm k A]

local notation "D" => Dual k A
local notation "I" => augIdeal (k := k) (A := A)

omit [IsCocomm k A] in
private theorem conv_apply_primitive {a : A} (ha : Bialgebra.IsPrimitiveElem k a) (ξ η : D) :
    (ξ * η) a = ξ 1 * η a + ξ a * η 1 := by
  rw [LinearMap.convMul_apply, Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul.mp ha]
  simp

private def restrictEvaluation (a : A) : Module.Dual k (I) :=
  ((Module.Dual.eval k A a).comp (WithConv.linearEquiv k (Module.Dual k A)).toLinearMap).comp
    ((I).subtype.restrictScalars k)

private theorem restrictEvaluation_mul_eq_zero (x : primitiveElements k A) (ξ η : I) :
    restrictEvaluation k A x.val (ξ * η) = 0 := by
  change (ξ.val * η.val) x.val = 0
  rw [conv_apply_primitive k A ((mem_primitiveElements_iff k A x.val).mp x.property),
    mem_augIdeal.mp ξ.property, mem_augIdeal.mp η.property, zero_mul, mul_zero, add_zero]

/-- Evaluation at a primitive element is linear on the augmentation ideal
of the dual algebra and vanishes on its square. -/
def primitiveDualCotangent : primitiveElements k A →ₗ[k] Module.Dual k (I).Cotangent where
  toFun x := Ideal.Cotangent.lift (restrictEvaluation k A x.val)
    (restrictEvaluation_mul_eq_zero k A x)
  map_add' x y := by
    apply LinearMap.ext
    intro ξ
    obtain ⟨ξ, rfl⟩ := (I).toCotangent_surjective ξ
    change ξ.val (x.val + y.val) = ξ.val x.val + ξ.val y.val
    exact map_add ξ.val.ofConv _ _
  map_smul' c x := by
    apply LinearMap.ext
    intro ξ
    obtain ⟨ξ, rfl⟩ := (I).toCotangent_surjective ξ
    change ξ.val (c • x.val) = c • ξ.val x.val
    exact map_smul ξ.val.ofConv _ _

@[simp]
theorem primitiveDualCotangent_apply (x : primitiveElements k A) (ξ : I) :
    primitiveDualCotangent k A x ((I).toCotangent ξ) = ξ.val x.val := rfl

private def augmentationProjection : D →ₗ[k] I :=
  let e := (Module.Dual.eval k A (1 : A)).comp (WithConv.linearEquiv k (Module.Dual k A)).toLinearMap
  (LinearMap.id - e.smulRight (1 : D)).codRestrict ((I).restrictScalars k)
    sub_smul_one_mem_augIdeal

omit [IsCocomm k A] in
private theorem augmentationProjection_val (ξ : D) :
    (augmentationProjection k A ξ).val = ξ - ξ 1 • 1 := rfl

omit [IsCocomm k A] in
private theorem augmentationProjection_one :
    augmentationProjection k A 1 = 0 := by
  apply Subtype.ext
  rw [augmentationProjection_val, convOne_apply_one, one_smul, sub_self]
  rfl

omit [IsCocomm k A] in
private theorem augmentationProjection_mem {ξ : D} (hξ : ξ ∈ I) :
    augmentationProjection k A ξ = ⟨ξ, hξ⟩ := by
  apply Subtype.ext
  rw [augmentationProjection_val, mem_augIdeal.mp hξ, zero_smul, sub_zero]

/-- Ordinary primitive elements pair perfectly with the augmentation
cotangent space of the finite convolution dual. -/
def primitiveDualCotangentEquiv [Module.Finite k A] :
    primitiveElements k A ≃ₗ[k] Module.Dual k (I).Cotangent :=
  LinearEquiv.ofBijective (primitiveDualCotangent k A) (by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply (bidualLinear k A).injective
      apply WithConv.ofConv_injective
      apply LinearMap.ext
      intro ξ
      change ξ a.val = ξ b.val
      have ha := ((mem_primitiveElements_iff k A a.val).mp a.property).counit_eq_zero
      have hb := ((mem_primitiveElements_iff k A b.val).mp b.property).counit_eq_zero
      have he := congrArg (fun f : Module.Dual k (I).Cotangent =>
        f ((I).toCotangent (augmentationProjection k A ξ))) hab
      simpa only [primitiveDualCotangent_apply, augmentationProjection_val, sub_apply',
        smul_apply', one_apply', ha, hb, mul_zero, sub_zero] using he
    · intro η
      let d : Module.Dual k D :=
        η.comp (((I).toCotangent.restrictScalars k).comp (augmentationProjection k A))
      obtain ⟨a, ha⟩ := (bidualLinear k A).surjective (toConv d)
      have he (ξ : D) : ξ a = η ((I).toCotangent (augmentationProjection k A ξ)) :=
        congrArg (fun w : Dual k D => w.ofConv ξ) ha
      have hε : counit (R := k) a = 0 := by
        simpa only [one_apply', augmentationProjection_one, map_zero] using he 1
      have hsq : a ∈ killedBy (I ^ 2) := by
        intro ξ hξ
        have hI : ξ ∈ I := Ideal.pow_le_self two_ne_zero hξ
        rw [he, augmentationProjection_mem k A hI,
          (Ideal.toCotangent_eq_zero _ ⟨ξ, hI⟩).mpr hξ, map_zero]
      have hap : a ∈ primitiveElements k A := (mem_primitiveElements_iff k A a).mpr
        (isPrimitiveElem_of_mem_killedBy hε hsq)
      refine ⟨⟨a, hap⟩, LinearMap.ext fun ξ => ?_⟩
      obtain ⟨ξ, rfl⟩ := (I).toCotangent_surjective ξ
      rw [primitiveDualCotangent_apply, he, augmentationProjection_mem k A ξ.property])

@[simp]
theorem primitiveDualCotangentEquiv_apply [Module.Finite k A]
    (x : primitiveElements k A) (ξ : I) :
    primitiveDualCotangentEquiv k A x ((I).toCotangent ξ) = ξ.val x.val := rfl

end Langlands.DieudonneCovectors
