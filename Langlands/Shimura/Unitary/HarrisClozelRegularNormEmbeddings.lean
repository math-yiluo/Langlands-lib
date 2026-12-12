import Langlands.Algebra.CentralSimple.NumberFieldUnitaryEmbeddingProof
import Langlands.Algebra.CentralSimple.UnitaryEmbeddingFixedField
import Langlands.JacquetLanglands.MatchingCentralizers
import Langlands.Shimura.Unitary.HarrisClozelRegularNormField
import Langlands.Shimura.Unitary.UnitaryTwistedNormBaseChange

/-! # Unitary embeddings of the regular norm centralizer field -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false

open NumberField
open scoped TensorProduct

namespace Langlands.Shimura.HarrisClozel

open Langlands.CentralSimple Langlands.JacquetLanglands
open Langlands.Global Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root
open Langlands.Shimura.AlgebraInvolution

universe u

variable {E F A : Type u} [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F]
  [IsTotallyComplex F] [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  (σ : SecondKindInvolution E F A) (δ : Aˣ)

set_option hygiene false in
local notation "s" => σ.involution
set_option hygiene false in
local notation "a" => (s).twistedNorm δ
set_option hygiene false in
local notation "C" => (s).normCentralizer δ
set_option hygiene false in
local notation "CF" => Subalgebra.centralizer F {(a).val}
set_option hygiene false in
local notation "c" => (s).normCentralizerInvolution δ

/-- The centralizer of the norm, defined over the real field of the involution,
contains the scalar CM field and is an algebra over it. -/
@[instance_reducible]
def regularNormCentralizerCMAlgebra : Algebra F C :=
  inferInstanceAs (Algebra F CF)

private local instance : Algebra F C := regularNormCentralizerCMAlgebra σ δ
private local instance : IsScalarTower E F C where
  smul_assoc x y z := Subtype.ext (smul_assoc x y z.val)
private local instance : FiniteDimensional F C :=
  FiniteDimensional.of_injective (CF).val.toLinearMap Subtype.val_injective

/-- Over `R`, the norm centralizer embeds into the scalar extension of the
division datum with compatible involutions and CM scalars. -/
def HasRegularNormUnitaryEmbeddingAt (R : Type u) [CommRing R] [Algebra E R] : Prop :=
  ∃ j : R ⊗[E] C →ₐ[R] R ⊗[E] A,
    Function.Injective j ∧
    (∀ x : F, j ((1 : R) ⊗ₜ[E] algebraMap F C x) = (1 : R) ⊗ₜ[E] algebraMap F A x) ∧
    ∀ y, j ((c).baseChange R y) = (s).baseChange R (j y)

/-- At every completion, the norm centralizer admits an
involution-preserving embedding into the original division datum. -/
def HasLocalRegularNormUnitaryEmbeddings : Prop :=
  ∀ v : Place E, HasRegularNormUnitaryEmbeddingAt σ δ (placeCompletion E v)

/-- The norm can be conjugated into the given unitary group at each completion
of the field of the involution. -/
def IsLocallyUnitaryTwistedNorm : Prop :=
  ∀ v : Place E,
    let R := placeCompletion E v
    ∃ x : (R ⊗[E] A)ˣ, x⁻¹ * baseChangeUnit R a * x ∈ ((s).baseChange R).unitary

variable [hreg : Fact (IsRegular F A (σ.involution.twistedNorm δ))]

private local instance : Field C := regularNormCentralizerField σ δ hreg.out

omit [NumberField E] [IsTotallyReal E] [NumberField F] [IsTotallyComplex F]
  [Algebra.IsQuadraticExtension E F] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A] in
private theorem adjoin_singleton_le_centralizer (y : A) :
    Algebra.adjoin F {y} ≤ Subalgebra.centralizer F {y} :=
  Algebra.adjoin_le (Set.singleton_subset_iff.mpr
    ((Subalgebra.mem_centralizer_iff F).mpr fun b hb => by rw [Set.mem_singleton_iff.mp hb]))

private theorem regularNormCentralizer_eq_adjoin : CF = Algebra.adjoin F {(a).val} := by
  refine le_antisymm ?_ (adjoin_singleton_le_centralizer (a).val)
  intro x hx
  have hcomm : Commute x (a).val :=
    ((Subalgebra.mem_centralizer_iff F).mp hx (a).val (Set.mem_singleton _)).symm
  obtain ⟨coeff, hcoeff⟩ := exists_sum_pow_of_commute_regular_division F A hreg.out hcomm
  rw [hcoeff]
  exact Subalgebra.sum_mem _ fun i _ =>
    Subalgebra.smul_mem _ (pow_mem (Algebra.subset_adjoin (Set.mem_singleton (a).val)) _) (coeff i)

/-- The centralizer field has degree over the CM field equal to the reduced
degree of the division algebra. -/
theorem regularNormCentralizer_finrank_cm :
    Module.finrank F C = reducedDegree F A := by
  change Module.finrank F CF = _
  rw [regularNormCentralizer_eq_adjoin σ δ]
  change Module.finrank F (Langlands.CentralDivision.residueGeneratorSubalgebra F A (a).val) = _
  rw [Langlands.CentralDivision.residueGeneratorSubalgebra_finrank,
    ← reducedCharpoly_eq_minpoly_of_separable F A (a).val hreg.out, reducedCharpoly_natDegree]

private def asFirstKind {B : Type u} [Ring B] [Algebra E B]
    (τ : AlgebraInvolution E B) : FirstKindInvolution E B :=
  ⟨τ.linear, τ.map_one, τ.map_mul, τ.involutive⟩

/-- The norm centralizer involution acts on the CM scalars by conjugation. -/
theorem normCentralizerInvolution_onCM (x : F) :
    c (algebraMap F C x) = algebraMap F C (cmConjugation E F x) := by
  apply Subtype.ext
  change δ.val * s (algebraMap F A x) * (δ⁻¹ : Aˣ).val = algebraMap F A (cmConjugation E F x)
  rw [σ.onCenter, (Algebra.commutes (cmConjugation E F x) δ.val).symm, mul_assoc,
    Units.mul_inv, mul_one]

set_option hygiene false in
local notation "C₀" => regularNormFixedField σ δ

private def regularNormFixedFieldComparison :
    C₀ ≃ₐ[E] unitaryEmbeddingFixedField (asFirstKind c) where
  toFun x := ⟨x.val, (mem_unitaryEmbeddingFixedField (asFirstKind c) _).mpr
    ((mem_regularNormFixedField σ δ _).mp x.property)⟩
  invFun x := ⟨x.val, (mem_regularNormFixedField σ δ _).mpr
    ((mem_unitaryEmbeddingFixedField (asFirstKind c) _).mp x.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private theorem normCentralizerInvolution_onCM_conjugation (x : F) :
    asFirstKind c (algebraMap F C x) = algebraMap F C (conjugation E F x) := by
  change c (algebraMap F C x) = _
  rw [normCentralizerInvolution_onCM,
    conjugation_unique E F _ (cmConjugation_ne_one E F)]

/-- Extending the fixed field of a regular norm centralizer by the CM scalars
recovers the centralizer field. -/
def regularNormFixedFieldCMBaseChangeEquiv : F ⊗[E] C₀ ≃ₐ[F] C :=
  (Algebra.TensorProduct.congr
    (AlgEquiv.refl : F ≃ₐ[F] F) (regularNormFixedFieldComparison σ δ)).trans
      (unitaryEmbeddingFixedFieldTensorEquiv (asFirstKind c)
        (normCentralizerInvolution_onCM_conjugation σ δ))

@[simp] theorem regularNormFixedFieldCMBaseChangeEquiv_tmul (x : F) (y : C₀) :
    regularNormFixedFieldCMBaseChangeEquiv σ δ (x ⊗ₜ[E] y) = algebraMap F C x * y.val := by
  unfold regularNormFixedFieldCMBaseChangeEquiv
  rw [AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  erw [unitaryEmbeddingFixedFieldTensorEquiv_tmul]
  rfl

private theorem commute_tensorScalar {R : Type u} [CommRing R] [Algebra E R]
    (x : F) (z : R ⊗[E] A) : Commute ((1 : R) ⊗ₜ[E] algebraMap F A x) z := by
  induction z using TensorProduct.inductionOn with
  | tmul r y => exact (Commute.one_left r).tmul (Algebra.commutes x y)
  | add y z hy hz => exact hy.add_right hz

/-- Conjugation of the extended regular norm into the unitary group carries
the whole norm centralizer into the algebra with compatible involution. -/
theorem hasRegularNormUnitaryEmbeddingAt_of_unitaryConj (R : Type u) [CommRing R]
    [Algebra E R] [Module.Flat E R] (x : (R ⊗[E] A)ˣ)
    (hx : x⁻¹ * baseChangeUnit R a * x ∈ ((s).baseChange R).unitary) :
    HasRegularNormUnitaryEmbeddingAt σ δ R := by
  let sR := (s).baseChange R
  let aR := baseChangeUnit (k := E) R a
  let γ := x⁻¹ * aR * x
  let i := Algebra.TensorProduct.map (AlgHom.id R R) (C).val
  let j := UnitaryEmbeddingReduction.conjugateHom x⁻¹ i
  let f := (j.restrictScalars E).comp (Algebra.TensorProduct.includeRight : C →ₐ[E] R ⊗[E] C)
  have hj (y : R ⊗[E] C) : j y = (x⁻¹ : (R ⊗[E] A)ˣ).val * i y * x.val := by
    rw [UnitaryEmbeddingReduction.conjugateHom_apply, inv_inv]
  have hi : Function.Injective i :=
    Subtype.val_injective.comp (normCentralizerBaseChangeEquiv R s δ).injective
  have hinj : Function.Injective j := by
    intro p q hpq
    apply hi
    have h := congrArg (fun z => x.val * z * (x⁻¹ : (R ⊗[E] A)ˣ).val) hpq
    rw [hj, hj] at h
    simpa [mul_assoc] using h
  have hf (u : F) : f (algebraMap F C u) = (1 : R) ⊗ₜ[E] algebraMap F A u := by
    let b := (1 : R) ⊗ₜ[E] algebraMap F A u
    change j ((1 : R) ⊗ₜ[E] algebraMap F C u) = b
    rw [hj]
    change (x⁻¹ : (R ⊗[E] A)ˣ).val * b * x.val = b
    rw [mul_assoc, (commute_tensorScalar u x.val).eq, ← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨j, hinj, hf, ?_⟩
  let aC := (s).normCentralizerUnitsOfCommute δ a (Commute.refl a)
  have ha : f aC.val = γ.val := by
    change j ((1 : R) ⊗ₜ[E] aC.val) = γ.val
    rw [hj]
    rfl
  have hunit : Units.map f.toMonoidHom aC = γ := Units.ext ha
  have haInv : f (aC⁻¹ : Cˣ).val = (γ⁻¹ : (R ⊗[E] A)ˣ).val := by
    have := congrArg Units.val (_root_.map_inv (Units.map f.toMonoidHom) aC)
    rw [hunit] at this
    exact this
  have hc : c aC.val = (aC⁻¹ : Cˣ).val :=
    Subtype.ext ((s).twistLinear_twistedNorm δ)
  have hγ : sR γ.val = (γ⁻¹ : (R ⊗[E] A)ˣ).val := by
    have hs : γ * sR.units γ = 1 := Units.ext ((sR.mem_unitary_iff γ).mp hx)
    have he : sR.units γ = γ⁻¹ := by
      calc
        sR.units γ = γ⁻¹ * (γ * sR.units γ) := by group
        _ = γ⁻¹ := by rw [hs, mul_one]
    exact congrArg Units.val he
  let P : Subalgebra F C :=
    { carrier := {z | f (c z) = sR (f z)}
      zero_mem' := by change f (c 0) = sR (f 0); simp only [map_zero]
      one_mem' := by change f (c 1) = sR (f 1); simp only [apply_one, _root_.map_one]
      add_mem' {p q} hp hq := by
        change f (c (p + q)) = sR (f (p + q))
        rw [apply_add, map_add, map_add, apply_add,
          show f (c p) = sR (f p) from hp, show f (c q) = sR (f q) from hq]
      mul_mem' {p q} hp hq := by
        change f (c (p * q)) = sR (f (p * q))
        rw [apply_mul, _root_.map_mul, _root_.map_mul, apply_mul,
          show f (c p) = sR (f p) from hp, show f (c q) = sR (f q) from hq]
      algebraMap_mem' := fun u => by
        change f (c (algebraMap F C u)) = sR (f (algebraMap F C u))
        rw [normCentralizerInvolution_onCM, hf, hf, baseChange_tmul, σ.onCenter] }
  have haP : aC.val ∈ P := by
    change f (c aC.val) = sR (f aC.val)
    rw [hc, ha, haInv, hγ]
  have hall (z : C) : f (c z) = sR (f z) := by
    have hz : Commute z.val (a).val := ((s).mem_normCentralizer_iff δ z.val).mp z.2
    obtain ⟨d, hd⟩ := exists_sum_pow_of_commute_regular_division F A hreg.out hz
    have he : z = ∑ n, d n • aC.val ^ (n : ℕ) := by
      apply Subtype.ext
      change z.val = (CF).val (∑ n, d n • (aC.val : CF) ^ (n : ℕ))
      rw [map_sum]
      simp only [map_smul, map_pow]
      exact hd
    change z ∈ P
    rw [he]
    exact Subalgebra.sum_mem P fun n _ => Subalgebra.smul_mem P (pow_mem haP _) (d n)
  intro y
  induction y using TensorProduct.inductionOn with
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul r z =>
    have he (z : C) : r ⊗ₜ[E] z = r • ((1 : R) ⊗ₜ[E] z) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp only [baseChange_tmul, he, map_smul]
    exact congrArg (r • ·) (hall z)

/-- Conjugation into the unitary group at each completion gives
an involution-preserving embedding there. -/
theorem hasLocalRegularNormUnitaryEmbeddings_of_locallyUnitary
    (h : IsLocallyUnitaryTwistedNorm σ δ) : HasLocalRegularNormUnitaryEmbeddings σ δ := by
  intro v
  obtain ⟨x, hx⟩ := h v
  exact hasRegularNormUnitaryEmbeddingAt_of_unitaryConj σ δ (placeCompletion E v) x hx

/-- If the regular norm centralizer embeds with its involution at every
completion, the norm is conjugate by a rational unit to a rational unitary point. -/
theorem exists_unitary_conj_of_localRegularNormUnitaryEmbeddings
    (hloc : HasLocalRegularNormUnitaryEmbeddings σ δ) :
    ∃ (x : Aˣ) (g : (s).unitary), x⁻¹ * a * x = g.val := by
  have hcm : cmConjugation E F = conjugation E F :=
    conjugation_unique E F _ (cmConjugation_ne_one E F)
  have hdim : Module.finrank F A = Module.finrank F C ^ 2 := by
    rw [regularNormCentralizer_finrank_cm σ δ, pow_two]
    exact finrank_eq_reducedDegree_mul_self F A
  have hτ (x : F) : s (algebraMap F A x) = algebraMap F A (conjugation E F x) := by
    rw [σ.onCenter, hcm]
  have hc (x : F) : c (algebraMap F C x) = algebraMap F C (conjugation E F x) := by
    rw [normCentralizerInvolution_onCM, hcm]
  obtain ⟨j, hj⟩ :=
    numberFieldUnitaryEmbedding E F A C (asFirstKind s) (asFirstKind c) hτ hc hdim hloc
  let aC := (s).normCentralizerUnitsOfCommute δ a (Commute.refl a)
  have hCa : c aC.val = (aC⁻¹ : Cˣ).val :=
    Subtype.ext ((s).twistLinear_twistedNorm δ)
  let g := Units.map j.toMonoidHom aC
  have hg : g ∈ (s).unitary := ((s).mem_unitary_iff g).mpr (by
    change j aC.val * s (j aC.val) = 1
    have h := hj aC.val
    change j (c aC.val) = s (j aC.val) at h
    rw [← h, hCa, ← _root_.map_mul, Units.mul_inv, _root_.map_one])
  obtain ⟨x, hx⟩ := Langlands.CentralDivision.fieldEmbeddingsConjugate F A C j (CF).val
  refine ⟨x⁻¹, ⟨g, hg⟩, Units.ext ?_⟩
  change ((x⁻¹)⁻¹ : Aˣ).val * (a).val * (x⁻¹ : Aˣ).val = j aC.val
  rw [inv_inv]
  exact (hx aC.val).symm

/-- A regular twisted norm that is locally conjugate into the unitary group
at every place is rationally conjugate into the unitary group. -/
theorem exists_unitary_conj_of_locallyUnitaryTwistedNorm
    (h : IsLocallyUnitaryTwistedNorm σ δ) :
    ∃ (x : Aˣ) (g : (s).unitary), x⁻¹ * a * x = g.val :=
  exists_unitary_conj_of_localRegularNormUnitaryEmbeddings σ δ
    (hasLocalRegularNormUnitaryEmbeddings_of_locallyUnitary σ δ h)

end Langlands.Shimura.HarrisClozel
