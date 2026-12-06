import Langlands.Algebra.EnvelopingSymmetricEquiv
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-! # An equivariant tensor representative of an enveloping element -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace Langlands.Algebra.UniversalEnveloping

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type} [Field k] {L : Type*} [LieRing L] [LieAlgebra k L]

local notation "T" => TensorAlgebra k L
local notation "U" => UniversalEnvelopingAlgebra k L
local notation "S" => SymmetricAlgebra k L
local notation "ιT" => TensorAlgebra.ι k (M := L)
local notation "ιU" => UniversalEnvelopingAlgebra.ι k (L := L)
local notation "σ" => symmetricAlgebraSymmetrize k L

/-- The quotient to the enveloping algebra sends the tensor generators to Lie generators. -/
def envelopingQuotient : T →ₐ[k] U := TensorAlgebra.lift k (ιU).toLinearMap

@[simp] theorem envelopingQuotient_ι (x : L) : envelopingQuotient (ιT x) = ιU x :=
  TensorAlgebra.lift_ι_apply _ _

private theorem algHom_tprod {B : Type*} [Semiring B] [Algebra k B]
    (f : T →ₐ[k] B) {n : ℕ} (x : Fin n → L) :
    f (TensorAlgebra.tprod k L n x) = (List.ofFn fun i => f (ιT (x i))).prod := by
  simp only [TensorAlgebra.tprod_apply, map_list_prod, List.map_ofFn, Function.comp_def]

/-- Extension of a linear map on the generators to a tensor algebra endomorphism. -/
def tensorMap (f : L →ₗ[k] L) : T →ₐ[k] T := TensorAlgebra.lift k ((ιT).comp f)

@[simp] theorem tensorMap_ι (f : L →ₗ[k] L) (x : L) : tensorMap f (ιT x) = ιT (f x) :=
  TensorAlgebra.lift_ι_apply _ _

theorem tensorMap_tprod (f : L →ₗ[k] L) {n : ℕ} (x : Fin n → L) :
    tensorMap f (TensorAlgebra.tprod k L n x) = TensorAlgebra.tprod k L n (f ∘ x) := by
  rw [algHom_tprod, TensorAlgebra.tprod_apply]
  simp only [tensorMap_ι, Function.comp_apply]

private def symmetrizedEvaluation {B : Type*} [Ring B] [Algebra k B] (f : L →ₗ[k] B) :
    S →ₗ[k] B :=
  (UniversalEnvelopingAlgebra.lift k (LieHom.id : B →ₗ⁅k⁆ B)).toLinearMap.comp
    ((symmetricAlgebraSymmetrize k B).comp
      (SymmetricAlgebra.lift ((SymmetricAlgebra.ι k B).comp f)).toLinearMap)

private theorem symmetrizedEvaluation_prod {B : Type*} [Ring B] [Algebra k B] (f : L →ₗ[k] B)
    {n : ℕ} (x : Fin n → L) :
    symmetrizedEvaluation f ((List.ofFn fun i => SymmetricAlgebra.ι k L (x i)).prod) =
      (Fintype.card (Equiv.Perm (Fin n)) : k)⁻¹ •
        ∑ p : Equiv.Perm (Fin n), (List.ofFn fun i => f (x (p i))).prod := by
  simp only [symmetrizedEvaluation, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_list_prod, List.map_ofFn, Function.comp_def, SymmetricAlgebra.lift_ι_apply]
  have h : SymmetricAlgebra.algHom k B (TensorAlgebra.tprod k B n (f ∘ x)) =
      (List.ofFn fun i => SymmetricAlgebra.ι k B (f (x i))).prod := by
    rw [algHom_tprod]
    rfl
  rw [← h, symmetricAlgebraSymmetrize_algHom, tensorSymmetrize_tprod]
  simp only [symmetricWord_apply, orderedWord_apply, word,
    map_smul, map_sum, map_list_prod, List.map_ofFn, Function.comp_def,
    UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.id_apply]

private def symmetricTensorLift : S →ₗ[k] T := symmetrizedEvaluation ιT

private def tensorAverage : T →ₗ[k] T :=
  symmetricTensorLift.comp (SymmetricAlgebra.algHom k L).toLinearMap

private theorem tensorAverage_tprod {n : ℕ} (x : Fin n → L) :
    tensorAverage (TensorAlgebra.tprod k L n x) =
      (Fintype.card (Equiv.Perm (Fin n)) : k)⁻¹ •
        ∑ p : Equiv.Perm (Fin n), TensorAlgebra.tprod k L n (x ∘ p) := by
  simp only [tensorAverage, LinearMap.comp_apply, AlgHom.toLinearMap_apply, algHom_tprod]
  change symmetrizedEvaluation ιT ((List.ofFn fun i => SymmetricAlgebra.ι k L (x i)).prod) = _
  rw [symmetrizedEvaluation_prod]
  rfl

private theorem quotient_symmetricTensorLift (a : S) :
    envelopingQuotient (symmetricTensorLift a) = σ a := by
  obtain ⟨t, rfl⟩ := SymmetricAlgebra.algHom_surjective k L a
  have h : envelopingQuotient.toLinearMap.comp tensorAverage = tensorSymmetrize k L := by
    apply tensor_linearMap_ext_tprod k L
    intro n x
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, tensorAverage_tprod,
      tensorSymmetrize_tprod, symmetricWord_apply, orderedWord_apply, algHom_tprod,
      envelopingQuotient_ι, map_smul, map_sum, word, List.map_ofFn, Function.comp_def]
  exact LinearMap.congr_fun h t

private def derivationGenerators (δ : L →ₗ[k] L) : L →ₗ[k] TrivSqZeroExt T T where
  toFun x := (ιT x, ιT (δ x))
  map_add' x y := TrivSqZeroExt.ext (map_add ιT x y) (by
    change ιT (δ (x + y)) = ιT (δ x) + ιT (δ y)
    rw [map_add, map_add])
  map_smul' r x := TrivSqZeroExt.ext (map_smul ιT r x) (by
    change ιT (δ (r • x)) = r • ιT (δ x)
    rw [map_smul, map_smul])

private def derivationLift (δ : L →ₗ[k] L) : T →ₐ[k] TrivSqZeroExt T T :=
  TensorAlgebra.lift k (derivationGenerators δ)

private theorem derivationLift_fst (δ : L →ₗ[k] L) (t : T) : (derivationLift δ t).fst = t := by
  have h : (TrivSqZeroExt.fstHom k T T).comp (derivationLift δ) = AlgHom.id k T := by
    apply TensorAlgebra.hom_ext
    ext x
    change (derivationLift δ (ιT x)).fst = ιT x
    rw [derivationLift, TensorAlgebra.lift_ι_apply]
    rfl
  exact AlgHom.congr_fun h t

/-- Extend a linear endomorphism of the generator space by the Leibniz rule. -/
def tensorDerivation (δ : L →ₗ[k] L) : T →ₗ[k] T :=
  (LinearMap.snd k T T).comp (derivationLift δ).toLinearMap

@[simp] theorem tensorDerivation_ι (δ : L →ₗ[k] L) (x : L) :
    tensorDerivation δ (ιT x) = ιT (δ x) := by
  change (derivationLift δ (ιT x)).snd = _
  rw [derivationLift, TensorAlgebra.lift_ι_apply]
  rfl

@[simp] theorem tensorDerivation_one (δ : L →ₗ[k] L) : tensorDerivation δ 1 = 0 := by
  change (derivationLift δ 1).snd = _
  rw [map_one, TrivSqZeroExt.snd_one]

theorem tensorDerivation_mul (δ : L →ₗ[k] L) (s t : T) :
    tensorDerivation δ (s * t) = s * tensorDerivation δ t + tensorDerivation δ s * t := by
  change (derivationLift δ (s * t)).snd = _
  rw [map_mul]
  change (derivationLift δ s).fst * tensorDerivation δ t +
    tensorDerivation δ s * (derivationLift δ t).fst = _
  rw [derivationLift_fst, derivationLift_fst]

private theorem tprod_cons {n : ℕ} (a : L) (x : Fin n → L) :
    TensorAlgebra.tprod k L (n + 1) (Fin.cons a x) = ιT a * TensorAlgebra.tprod k L n x := by
  simp [TensorAlgebra.tprod_apply, List.ofFn_succ]

private theorem tensorDerivation_tprod (δ : L →ₗ[k] L) {n : ℕ} (x : Fin n → L) :
    tensorDerivation δ (TensorAlgebra.tprod k L n x) =
      ∑ i, TensorAlgebra.tprod k L n (Function.update x i (δ (x i))) := by
  induction n with
  | zero => simp [TensorAlgebra.tprod_apply]
  | succ n ih =>
    rw [← Fin.cons_self_tail x]
    simp only [tprod_cons, tensorDerivation_mul, tensorDerivation_ι, ih, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update, Finset.mul_sum]
    rw [add_comm]

private theorem tensorDerivation_tensorAverage (δ : L →ₗ[k] L) (t : T) :
    tensorDerivation δ (tensorAverage t) = tensorAverage (tensorDerivation δ t) := by
  have h : (tensorDerivation δ).comp tensorAverage = tensorAverage.comp (tensorDerivation δ) := by
    apply tensor_linearMap_ext_tprod k L
    intro n x
    simp only [LinearMap.comp_apply, tensorAverage_tprod, tensorDerivation_tprod,
      map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
    apply Finset.sum_congr rfl
    intro p _
    apply Fintype.sum_equiv p
    intro i
    rw [Function.update_comp_eq_of_injective _ p.injective]
    rfl
  exact LinearMap.congr_fun h t

private theorem tensorMap_tensorAverage (f : L →ₗ[k] L) (t : T) :
    tensorMap f (tensorAverage t) = tensorAverage (tensorMap f t) := by
  have h : (tensorMap f).toLinearMap.comp tensorAverage =
      tensorAverage.comp (tensorMap f).toLinearMap := by
    apply tensor_linearMap_ext_tprod k L
    intro n x
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, tensorAverage_tprod, tensorMap_tprod,
      map_smul, map_sum, Function.comp_assoc]
  exact LinearMap.congr_fun h t

/-- Compatibility of a tensor algebra evaluation with a commutator follows on generators. -/
theorem map_tensorDerivation {B : Type*} [Ring B] [Algebra k B]
    (δ : L →ₗ[k] L) (F : T →ₐ[k] B) (b : B)
    (hgen : ∀ x, F (ιT (δ x)) = ⁅b, F (ιT x)⁆) (t : T) :
    F (tensorDerivation δ t) = ⁅b, F t⁆ := by
  have h : F.toLinearMap.comp (tensorDerivation δ) =
      (LieAlgebra.ad k B b).comp F.toLinearMap := by
    apply tensor_linearMap_ext k L
    intro l
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LieAlgebra.ad_apply]
    induction l with
    | nil => simp [Ring.lie_def]
    | cons x l ih =>
      simp only [tensorWord_cons, tensorDerivation_mul, tensorDerivation_ι, map_mul, map_add,
        ih, hgen]
      simp only [Ring.lie_def]
      noncomm_ring
  exact LinearMap.congr_fun h t

private theorem quotient_ad_derivation (y : L) (t : T) :
    envelopingQuotient (tensorDerivation (LieAlgebra.ad k L y) t) =
      ⁅ιU y, envelopingQuotient t⁆ :=
  map_tensorDerivation (LieAlgebra.ad k L y) envelopingQuotient (ιU y)
    (fun x => by simp [LieAlgebra.ad_apply, LieHom.map_lie]) t

variable [CharZero k] [FiniteDimensional k L]

/-- Lift an enveloping element by inverse symmetrization and normalized tensor averaging. -/
def tensorSection : U →ₗ[k] T :=
  symmetricTensorLift.comp (symmetricAlgebraEnvelopingEquiv (k := k) (L := L)).symm.toLinearMap

@[simp] theorem quotient_tensorSection (z : U) : envelopingQuotient (tensorSection z) = z := by
  rw [tensorSection, LinearMap.comp_apply, LinearEquiv.coe_coe, quotient_symmetricTensorLift]
  exact (symmetricAlgebraEnvelopingEquiv (k := k) (L := L)).apply_symm_apply z

private theorem tensorSection_quotient_average (t : T) :
    tensorSection (envelopingQuotient (tensorAverage t)) = tensorAverage t := by
  change tensorSection (envelopingQuotient (symmetricTensorLift _)) = _
  rw [quotient_symmetricTensorLift]
  apply congrArg symmetricTensorLift
  exact (symmetricAlgebraEnvelopingEquiv (k := k) (L := L)).symm_apply_apply _

private theorem tensorSection_mem_range_average (z : U) : ∃ t : T, tensorAverage t = tensorSection z := by
  obtain ⟨t, ht⟩ := SymmetricAlgebra.algHom_surjective k L
    ((symmetricAlgebraEnvelopingEquiv (k := k) (L := L)).symm z)
  exact ⟨t, congrArg symmetricTensorLift ht⟩

/-- The tensor section of a central element is killed by the infinitesimal adjoint action. -/
theorem tensorDerivation_tensorSection_of_mem_center {z : U}
    (hz : z ∈ Subalgebra.center k U) (y : L) :
    tensorDerivation (LieAlgebra.ad k L y) (tensorSection z) = 0 := by
  obtain ⟨t, ht⟩ := tensorSection_mem_range_average z
  rw [← ht, tensorDerivation_tensorAverage, ← tensorSection_quotient_average,
    ← tensorDerivation_tensorAverage, ht, quotient_ad_derivation,
    quotient_tensorSection, Ring.lie_def, Subalgebra.mem_center_iff.mp hz (ιU y),
    sub_self, map_zero]

/-- The tensor representative respects any endomorphism compatible with the Lie generators. -/
theorem tensorMap_tensorSection (f : L →ₗ[k] L) (F : U →ₐ[k] U)
    (hF : ∀ x, F (ιU x) = ιU (f x)) (z : U) :
    tensorMap f (tensorSection z) = tensorSection (F z) := by
  have h : envelopingQuotient.comp (tensorMap f) = F.comp envelopingQuotient := by
    apply TensorAlgebra.hom_ext
    ext x
    change envelopingQuotient (tensorMap f (ιT x)) = F (envelopingQuotient (ιT x))
    rw [tensorMap_ι, envelopingQuotient_ι, envelopingQuotient_ι, hF]
  obtain ⟨t, ht⟩ := tensorSection_mem_range_average z
  rw [← ht, tensorMap_tensorAverage, ← tensorSection_quotient_average,
    ← tensorMap_tensorAverage, ht]
  exact congrArg tensorSection ((AlgHom.congr_fun h (tensorSection z)).trans
    (congrArg F (quotient_tensorSection z)))

end Langlands.Algebra.UniversalEnveloping
