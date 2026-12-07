import Langlands.Algebra.CentralSimple.NumberFieldUnitaryConjugateRepresentativesStatement
import Langlands.Shimura.PEL.HarrisKottwitzGeometricConjugateTransporter
import Langlands.Shimura.PEL.HarrisKottwitzRealCompletionConjugacy
import Langlands.Shimura.PEL.HarrisKottwitzUnitaryConjugacyHasse

/-! # Changing the real class of a rational Harris similitude -/

noncomputable section

open NumberField
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open CentralSimple GroupScheme.Quaternionic GroupScheme.SU3Root KottwitzReal TraceFormula
open Global (Place placeCompletion)

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "s" => D.rationalInvolution
local notation "sR" => (s).baseChange ℝ
local notation "sE" => D.involution
local notation "Gq" => (s).similitudes
local notation "G" => (s).Points ℝ
local notation "atReal" => (s).diagonalPoints ℝ
local notation "g" => (s).underlyingUnit

section FiniteConjugacy

omit [IsScalarTower E F A]

/-- Unitary conjugacy of the underlying units at every finite place of the totally real field. -/
def IsUnitaryConjAtEveryFinitePlace (γ η : Gq) : Prop :=
  ∀ v : Global.FinitePlace E,
    IsTwistedConjugate ((sE).baseChange (placeCompletion E (.inr v))).unitary (MonoidHom.id _)
      (extendUnit (placeCompletion E (.inr v)) (g γ))
      (extendUnit (placeCompletion E (.inr v)) (g η))

theorem IsUnitaryConjAtEveryFinitePlace.refl (γ : Gq) : D.IsUnitaryConjAtEveryFinitePlace γ γ :=
  fun _ => ⟨1, Subgroup.one_mem _, by simp⟩

theorem IsUnitaryConjAtEveryFinitePlace.symm {γ η : Gq}
    (h : D.IsUnitaryConjAtEveryFinitePlace γ η) : D.IsUnitaryConjAtEveryFinitePlace η γ :=
  fun v => (h v).symm

theorem IsUnitaryConjAtEveryFinitePlace.trans {γ η ζ : Gq}
    (h₁ : D.IsUnitaryConjAtEveryFinitePlace γ η) (h₂ : D.IsUnitaryConjAtEveryFinitePlace η ζ) :
    D.IsUnitaryConjAtEveryFinitePlace γ ζ :=
  fun v => (h₁ v).trans (h₂ v)

private def rationalSimilitudeAtPlace (v : Place E) :
    Gq →* ((sE).baseChange (placeCompletion E v)).similitudes := by
  let R := placeCompletion E v
  let j : A →ₐ[E] R ⊗[E] A := Algebra.TensorProduct.includeRight
  refine (s).map ((sE).baseChange R) j.toRingHom
    ((algebraMap E R).comp (algebraMap ℚ E)) (fun _ => rfl) ?_
  intro q
  change j (algebraMap ℚ A q) = algebraMap R (R ⊗[E] A) (algebraMap E R (algebraMap ℚ E q))
  rw [IsScalarTower.algebraMap_apply ℚ E A, j.commutes,
    IsScalarTower.algebraMap_apply E R (R ⊗[E] A)]

/-- Simultaneous rational similitude conjugation preserves the finite local unitary classes. -/
theorem IsUnitaryConjAtEveryFinitePlace.conj {γ η : Gq}
    (h : D.IsUnitaryConjAtEveryFinitePlace γ η) (k : Gq) :
    D.IsUnitaryConjAtEveryFinitePlace (k * γ * k⁻¹) (k * η * k⁻¹) := by
  intro v
  let R := placeCompletion E (.inr v)
  let σv := (sE).baseChange R
  let kv := D.rationalSimilitudeAtPlace (.inr v) k
  let e : Gq →* (R ⊗[E] A)ˣ := σv.underlyingUnit.comp (D.rationalSimilitudeAtPlace (.inr v))
  obtain ⟨u, hu, he⟩ := h v
  let w := kv * σv.unitaryInclusion ⟨u, hu⟩ * kv⁻¹
  have hw : w ∈ σv.multiplier.ker := by
    change σv.multiplier (kv * σv.unitaryInclusion ⟨u, hu⟩ * kv⁻¹) = 1
    rw [map_mul, map_mul, map_inv]
    change σv.multiplier kv * 1 * (σv.multiplier kv)⁻¹ = 1
    rw [mul_one, mul_inv_cancel]
  refine ⟨σv.underlyingUnit w, (σv.unitaryEquivKernel.symm ⟨w, hw⟩).property, ?_⟩
  have hw' : σv.underlyingUnit w = e k * u * (e k)⁻¹ := by
    show σv.underlyingUnit (kv * σv.unitaryInclusion ⟨u, hu⟩ * kv⁻¹) = _
    rw [map_mul, map_mul, map_inv]
    rfl
  change (σv.underlyingUnit w)⁻¹ * e (k * γ * k⁻¹) * σv.underlyingUnit w = e (k * η * k⁻¹)
  rw [hw', map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
  change u⁻¹ * e γ * u = e η at he
  calc
    _ = e k * (u⁻¹ * e γ * u) * (e k)⁻¹ := by group
    _ = _ := by rw [he]

end FiniteConjugacy

set_option backward.isDefEq.respectTransparency false in
/-- Two rational similitudes in the same real class that are unitarily conjugate at
every finite place of the totally real field are rationally conjugate. -/
theorem isConj_of_isConj_real_of_unitaryConj_finite
    (hD : D.IsDivision) (hr : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) {γ η : Gq}
    (hreal : IsConj (atReal γ) (atReal η))
    (hfinite : D.IsUnitaryConjAtEveryFinitePlace γ η) :
    IsConj γ η := by
  obtain ⟨d, hd, hc⟩ := D.exists_conj_commute_of_isConj_diagonalPoints hD ℝ hreal
  have hg : g η = d⁻¹⁻¹ * g γ * d⁻¹ := by simpa only [inv_inv] using hd
  have hcomm : Commute ((sE).leftGram d⁻¹) (g γ) := by
    change Commute ((s).leftGram d⁻¹) (g γ)
    rw [AlgebraInvolution.leftGram, AlgebraInvolution.units_inv, ← mul_inv_rev]
    exact hc.inv_left
  have hlocal (v : Place E) :
      IsTwistedConjugate ((sE).baseChange (placeCompletion E v)).unitary (MonoidHom.id _)
        (extendUnit (placeCompletion E v) (g γ))
        (extendUnit (placeCompletion E v) (d⁻¹⁻¹ * g γ * d⁻¹)) := by
    rw [← hg]
    cases v with
    | inl v =>
        change IsTwistedConjugate ((sE).baseChange v.Completion).unitary (MonoidHom.id _)
          (extendUnit v.Completion (g γ)) (extendUnit v.Completion (g η))
        have hv := D.realCompletionUnit_conj_of_isConj C hr hreal v
        rw [realCompletionUnit_diagonal, realCompletionUnit_diagonal] at hv
        exact hv
    | inr v => exact hfinite v
  obtain ⟨u, hu, he⟩ :=
    D.isUnitaryConj_of_isUnitaryConjAtEveryPlace γ hD d⁻¹ hcomm hlocal
  let : DivisionRing A := D.divisionRingOfIsDivision hD
  let k := (s).unitaryInclusion ⟨u, hu⟩
  refine isConj_iff.mpr ⟨k⁻¹, (s).underlyingUnit_injective (algebraMap ℚ A).injective ?_⟩
  rw [map_mul, map_mul, map_inv, inv_inv]
  exact he.trans hg.symm

private theorem scalar_mul_eq_reverse {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    {a b : Bˣ} {c : Rˣ} (h : a * b = AlgebraInvolution.scalarUnits c) :
    b * a = AlgebraInvolution.scalarUnits c := by
  rw [eq_inv_mul_of_mul_eq h, mul_assoc, (AlgebraInvolution.scalarUnits_commute c a).eq,
    ← mul_assoc, inv_mul_cancel, one_mul]

private def firstKind : FirstKindInvolution E A :=
  ⟨(sE).linear, (sE).map_one, (sE).map_mul, (sE).involutive⟩

omit [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
private theorem firstKind_onCenter (z : F) :
    D.firstKind (algebraMap F A z) = algebraMap F A (conjugation E F z) := by
  change (sE) (algebraMap F A z) = _
  rw [D.onCenter, conjugation_unique E F _ (cmConjugation_ne_one E F)]

include C in
set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Changing the real representative inside a stable class can be done by a rational
point that keeps the unitary conjugacy class at every finite place. -/
theorem exists_rationalRepresentative_atInfinity
    (hD : D.IsDivision) (hrep : NumberFieldUnitaryConjugateRepresentativesStatement.{0})
    (γ : Gq) (x : G) (hx : IsStablyConjugate D (atReal γ) x) :
    ∃ η : Gq, (s).multiplier η = (s).multiplier γ ∧ IsConj (atReal η) x ∧
      D.IsUnitaryConjAtEveryFinitePlace η γ := by
  let : DivisionRing A := D.divisionRingOfIsDivision hD
  let : FiniteDimensional F A := D.finite
  let : Algebra.IsCentral F A := D.central
  let c := (s).multiplier γ
  let cE := algebraMap ℚ E (c : ℚ)
  let y := atReal γ
  have hxy : multiplier (s) y = multiplier (s) x := multiplier_eq_of_isStablyConjugate D hx
  have hγ : D.firstKind (g γ : A) * (g γ : A) = algebraMap E A cE := by
    change (s) (g γ : A) * (g γ : A) = algebraMap E A (algebraMap ℚ E (c : ℚ))
    rw [← IsScalarTower.algebraMap_apply ℚ E A]
    exact congrArg Units.val (scalar_mul_eq_reverse
      (((s).mem_similitudes_iff_units γ.val).mp γ.property))
  let δ : ∀ v : Place E, (placeCompletion E v ⊗[E] A)ˣ
    | .inl v => D.realCompletionUnit v ((sR).underlyingUnit x)
    | .inr v => extendUnit (placeCompletion E (.inr v)) (g γ)
  have hγv (v : Place E) :
      D.firstKind.baseChange (placeCompletion E v)
        (extendUnit (F := E) (placeCompletion E v) (g γ) : placeCompletion E v ⊗[E] A) *
          (extendUnit (F := E) (placeCompletion E v) (g γ) : placeCompletion E v ⊗[E] A) =
        algebraMap E (placeCompletion E v ⊗[E] A) cE := by
    change ((1 : placeCompletion E v) ⊗ₜ[E] D.firstKind (g γ : A)) *
      ((1 : placeCompletion E v) ⊗ₜ[E] (g γ : A)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hγ]
    exact (Algebra.TensorProduct.includeRight :
      A →ₐ[E] placeCompletion E v ⊗[E] A).commutes cE
  have hδ (v : Place E) :
      D.firstKind.baseChange (placeCompletion E v) (δ v : placeCompletion E v ⊗[E] A) *
        (δ v : placeCompletion E v ⊗[E] A) = algebraMap E (placeCompletion E v ⊗[E] A) cE := by
    cases v with
    | inr v => exact hγv (.inr v)
    | inl v =>
        change D.firstKind.baseChange v.Completion
          (D.realCompletionUnit v ((sR).underlyingUnit x) : v.Completion ⊗[E] A) *
          (D.realCompletionUnit v ((sR).underlyingUnit x) : v.Completion ⊗[E] A) =
            algebraMap E (v.Completion ⊗[E] A) cE
        have hkernel : x * y⁻¹ ∈ (multiplier (s)).ker := by
          change multiplier (s) (x * y⁻¹) = 1
          rw [map_mul, map_inv, hxy, mul_inv_cancel]
        let project : G →* (v.Completion ⊗[E] A)ˣ :=
          (D.realCompletionUnit v).comp (sR).underlyingUnit
        let u := project (x * y⁻¹)
        have hu : u ∈ ((sE).baseChange v.Completion).unitary := by
          exact (D.realCompletionUnit_mem_unitary_iff _).mp
            ((sR).unitaryEquivKernel.symm ⟨x * y⁻¹, hkernel⟩).property v
        have hu1 : ((sE).baseChange v.Completion).units u * u = 1 := by
          simpa only [map_one] using scalar_mul_eq_reverse (c := (1 : v.Completionˣ))
            (Units.ext (((sE).baseChange v.Completion).mem_unitary_iff u |>.mp hu))
        have hvalue : D.realCompletionUnit v ((sR).underlyingUnit x) =
            u * extendUnit v.Completion (g γ) := by
          change project x = project (x * y⁻¹) * extendUnit v.Completion (g γ)
          rw [show extendUnit v.Completion (g γ) = project y from
            (D.realCompletionUnit_diagonal v γ).symm, ← map_mul, inv_mul_cancel_right]
        rw [hvalue, Units.val_mul, FirstKindInvolution.map_mul, mul_assoc,
          ← mul_assoc (D.firstKind.baseChange v.Completion (u : v.Completion ⊗[E] A))]
        have hval := congrArg Units.val hu1
        change D.firstKind.baseChange v.Completion (u : v.Completion ⊗[E] A) *
          (u : v.Completion ⊗[E] A) = 1 at hval
        rw [hval, one_mul]
        exact hγv (.inl v)
  have hambient (v : Place E) :
      ∃ z : (placeCompletion E v ⊗[E] A)ˣ,
        (δ v : placeCompletion E v ⊗[E] A) =
          (z⁻¹ : (placeCompletion E v ⊗[E] A)ˣ) *
            ((1 : placeCompletion E v) ⊗ₜ[E] (g γ : A)) * z := by
    cases v with
    | inl v =>
        obtain ⟨a, ha⟩ := isConj_iff.mp (D.realCompletionUnit_conj_of_isStablyConjugate C hx v)
        rw [realCompletionUnit_diagonal] at ha
        refine ⟨a⁻¹, ?_⟩
        change (D.realCompletionUnit v ((sR).underlyingUnit x) : v.Completion ⊗[E] A) =
          ((a⁻¹⁻¹ : (v.Completion ⊗[E] A)ˣ) : v.Completion ⊗[E] A) *
            ((1 : v.Completion) ⊗ₜ[E] (g γ : A)) * (a⁻¹ : (v.Completion ⊗[E] A)ˣ)
        rw [inv_inv]
        exact (congrArg Units.val ha).symm
    | inr v => exact ⟨1, by simp only [Units.val_one, inv_one, one_mul, mul_one]; rfl⟩
  obtain ⟨a, ha, hl⟩ := hrep E F A D.firstKind D.firstKind_onCenter (g γ) cE hγ δ hδ hambient
    (Filter.Eventually.of_forall fun v => ⟨1, Subgroup.one_mem _, by
      simp only [inv_one, Units.val_one, one_mul, mul_one]
      rfl⟩)
  let b := a⁻¹ * g γ * a
  have hb : (s).units b * b = AlgebraInvolution.scalarUnits c := by
    apply Units.ext
    change D.firstKind (b : A) * (b : A) = algebraMap ℚ A (c : ℚ)
    rw [IsScalarTower.algebraMap_apply ℚ E A]
    exact ha
  let η : Gq := ⟨(b, c), ((s).mem_similitudes_iff_units (b, c)).mpr (scalar_mul_eq_reverse hb)⟩
  have hloc (v : Place E) :
      IsTwistedConjugate ((sE).baseChange (placeCompletion E v)).unitary (MonoidHom.id _)
        (extendUnit (placeCompletion E v) (g η)) (δ v) := by
    obtain ⟨u, hu, he⟩ := hl v
    exact ⟨u, (((sE).baseChange (placeCompletion E v)).mem_unitary_iff u).mpr hu,
      Units.ext he.symm⟩
  refine ⟨η, rfl, D.isConj_of_realCompletionUnit_conj (x := atReal η) (y := x) ?_ ?_,
    fun v => hloc (.inr v)⟩
  · exact hxy
  · intro v
    rw [realCompletionUnit_diagonal]
    exact hloc (.inl v)

end Langlands.Shimura.CentralSimpleUnitaryData
