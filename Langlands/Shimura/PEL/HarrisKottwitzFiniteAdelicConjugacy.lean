import Langlands.Shimura.PEL.HarrisKottwitzFiniteGram
import Langlands.Shimura.PEL.HarrisKottwitzRepresentativeAtInfinity

/-! # Finite adelic unitary conjugacy for rational Harris similitudes -/

noncomputable section

open NumberField Filter
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open CentralSimple TraceFormula
open Global (FiniteAdeles FiniteCompletion placeCompletion)
open Global.FiniteAlgebraAdelicCoordinates
open Global.AdelicFunctoriality (finiteAdeleTensorEquiv finiteAdeleTensorEquiv_tmul)
open scoped Global.AdelicFunctoriality.FiniteAdeleExtension

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "s" => D.involution
local notation "Af" => FiniteAdeles E
local notation "sAf" => (s).baseChange Af

omit [Algebra ℚ A] [IsScalarTower ℚ E A] in
set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Finite local unitary conjugators of an ambient conjugate can be assembled into one
finite adelic unitary conjugator in the division case. -/
theorem exists_finiteAdelicUnitaryConjugator (hD : D.IsDivision) (g a : Aˣ)
    (ha : Commute ((s).leftGram a) g)
    (hlocal : ∀ v : Global.FinitePlace E,
      IsTwistedConjugate ((s).baseChange (FiniteCompletion E v)).unitary (MonoidHom.id _)
        (extendUnit (FiniteCompletion E v) g) (extendUnit (FiniteCompletion E v) (a⁻¹ * g * a))) :
    IsTwistedConjugate (sAf).unitary (MonoidHom.id _)
      (extendUnit Af g) (extendUnit Af (a⁻¹ * g * a)) := by
  classical
  let := D.divisionRingOfIsDivision hD
  let m := (s).leftGram a
  obtain ⟨t, ht⟩ := D.exists_finiteAdelicGram_onCofinite hD m.ne_zero
    (congrArg Units.val ((s).units_leftGram a)) (congrArg Units.val ha.eq)
  let aA := extendUnit (F := E) Af a
  let positive : Af ⊗[E] A := (sAf) t * ↑(((sAf).units aA)⁻¹)
  let inverse : Af ⊗[E] A := (aA⁻¹ : (Af ⊗[E] A)ˣ) * t
  let good (v : Global.FinitePlace E) :=
    let R := FiniteCompletion E v
    let tv := evalTensor v t
    Commute tv ((1 : R) ⊗ₜ[E] (g : A)) ∧
      tv * (s).baseChange R tv = (1 : R) ⊗ₜ[E] (m : A) ∧
      (s).baseChange R tv * tv = (1 : R) ⊗ₜ[E] (m : A)
  have hex (v : Global.FinitePlace E) :
      let R := FiniteCompletion E v
      ∃ u : (R ⊗[E] A)ˣ, u ∈ ((s).baseChange R).unitary ∧
        u⁻¹ * extendUnit R g * u = extendUnit R (a⁻¹ * g * a) ∧
        (good v → (u : R ⊗[E] A) = evalTensor v positive ∧
          ((u⁻¹ : (R ⊗[E] A)ˣ) : R ⊗[E] A) = evalTensor v inverse) := by
    let R := FiniteCompletion E v
    let σv := (s).baseChange R
    let tv := evalTensor v t
    let gR := extendUnit (F := E) R g
    let aR := extendUnit (F := E) R a
    let mR := extendUnit (F := E) R m
    have hmR : σv.leftGram aR = mR := by
      apply Units.ext
      change ((1 : R) ⊗ₜ[E] (a : A)) * ((1 : R) ⊗ₜ[E] (s) (a : A)) =
        (1 : R) ⊗ₜ[E] ((a : A) * (s) (a : A))
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    by_cases h : good v
    · have hgu : Commute tv (gR : R ⊗[E] A) := h.1
      have h₁ : tv * σv tv = (mR : R ⊗[E] A) := h.2.1
      have h₂ : σv tv * tv = (mR : R ⊗[E] A) := h.2.2
      have huv : Commute tv (σv tv) := h₁.trans h₂.symm
      have htUnit : IsUnit tv :=
        (huv.isUnit_mul_iff.mp (h₁ ▸ mR.isUnit : IsUnit (tv * σv tv))).1
      let c := htUnit.unit
      have hc : (c : R ⊗[E] A) = tv := htUnit.unit_spec
      have hcc : Commute c gR := by
        apply Units.ext
        change (c : R ⊗[E] A) * (gR : R ⊗[E] A) = (gR : R ⊗[E] A) * (c : R ⊗[E] A)
        rw [hc, hgu.eq]
      have hcGram : σv.leftGram aR = σv.leftGram c := by
        rw [hmR]
        apply Units.ext
        change (mR : R ⊗[E] A) = (c : R ⊗[E] A) * σv (c : R ⊗[E] A)
        rw [hc, h₁]
      let u := c⁻¹ * aR
      refine ⟨u, (σv.leftGram_eq_leftGram_iff c aR).mp hcGram, ?_, ?_⟩
      · change u⁻¹ * gR * u = extendUnit R (a⁻¹ * g * a)
        simp only [extendUnit, map_mul, map_inv]
        change u⁻¹ * gR * u = aR⁻¹ * gR * aR
        calc
          _ = aR⁻¹ * (c * gR) * c⁻¹ * aR := by dsimp [u]; group
          _ = _ := by rw [hcc.eq]; group
      · intro _
        have hu : u = σv.units c * (σv.units aR)⁻¹ := by
          change aR * σv.units aR = c * σv.units c at hcGram
          calc
            u = c⁻¹ * (aR * σv.units aR) * (σv.units aR)⁻¹ := by dsimp [u]; group
            _ = c⁻¹ * (c * σv.units c) * (σv.units aR)⁻¹ := by rw [hcGram]
            _ = _ := by group
        refine ⟨?_, ?_⟩
        · rw [hu]
          change σv (c : R ⊗[E] A) * ↑((σv.units aR)⁻¹) = evalTensor v positive
          dsimp only [positive]
          rw [hc, map_mul]
          have he : evalTensor v ((sAf) t) = σv tv :=
            (s).changeCoefficients_involution (eval v) t
          rw [he]
          rfl
        · change ((u⁻¹ : (R ⊗[E] A)ˣ) : R ⊗[E] A) = _
          dsimp only [inverse]
          rw [show u⁻¹ = aR⁻¹ * c from by simp [u], Units.val_mul, hc, map_mul]
          rfl
    · obtain ⟨u, hu, he⟩ := hlocal v
      exact ⟨u, hu, he, fun h' => (h h').elim⟩
  choose u hu using hex
  have hval : EventuallyIntegral D.totallyRealBasis (fun v => (u v).val) := by
    filter_upwards [show ∀ᶠ v in cofinite, good v from ht,
      eventuallyIntegral_evalTensor D.totallyRealBasis positive] with v hv hi
    rw [((hu v).2.2 hv).1]
    exact hi
  have hinv : EventuallyIntegral D.totallyRealBasis (fun v => ((u v)⁻¹).val) := by
    filter_upwards [show ∀ᶠ v in cofinite, good v from ht,
      eventuallyIntegral_evalTensor D.totallyRealBasis inverse] with v hv hi
    rw [((hu v).2.2 hv).2]
    exact hi
  let uA := unitsOfCoordinates D.totallyRealBasis u hval hinv
  have hcoord (v : Global.FinitePlace E) :
      Units.map (evalTensor v).toMonoidHom uA = u v :=
    unitsOfCoordinates_eval D.totallyRealBasis _ _ _ _
  refine ⟨uA, ?_, ?_⟩
  · rw [AlgebraInvolution.mem_unitary_iff]
    apply ext_evalTensor D.totallyRealBasis
    intro v
    have hσ : evalTensor v ((sAf) (uA : Af ⊗[E] A)) =
        (s).baseChange (FiniteCompletion E v) (evalTensor v (uA : Af ⊗[E] A)) :=
      (s).changeCoefficients_involution (eval v) uA
    have hv : evalTensor v (uA : Af ⊗[E] A) = (u v).val := congrArg Units.val (hcoord v)
    rw [map_mul, map_one, hσ, hv]
    exact (((s).baseChange (FiniteCompletion E v)).mem_unitary_iff _).mp (hu v).1
  · change uA⁻¹ * extendUnit Af g * uA = extendUnit Af (a⁻¹ * g * a)
    apply Units.ext
    apply ext_evalTensor D.totallyRealBasis
    intro v
    let ev := Units.map (evalTensor (A := A) v).toMonoidHom
    change (ev (uA⁻¹ * extendUnit Af g * uA)).val =
      (ev (extendUnit Af (a⁻¹ * g * a))).val
    have h := (hu v).2.1
    change (u v)⁻¹ * ev (extendUnit Af g) * u v = ev (extendUnit Af (a⁻¹ * g * a)) at h
    rw [map_mul, map_mul, map_inv, show ev uA = u v from hcoord v, h]

private def finiteCoeffEquiv : E ⊗[ℚ] FiniteAdeles ℚ ≃ₐ[E] Af :=
  AlgEquiv.ofRingEquiv (f :=
    (Algebra.TensorProduct.comm ℚ E (FiniteAdeles ℚ)).toRingEquiv.trans
      (finiteAdeleTensorEquiv ℚ E).toRingEquiv) fun e => by
    change finiteAdeleTensorEquiv ℚ E ((1 : FiniteAdeles ℚ) ⊗ₜ[ℚ] e) = _
    rw [finiteAdeleTensorEquiv_tmul, map_one, one_mul]

/-- Restricting scalars from the totally real field identifies the two finite adelic
tensor realizations of the Harris algebra. -/
def finiteAdelicScalarEquiv : FiniteAdeles ℚ ⊗[ℚ] A ≃+* Af ⊗[E] A :=
  (UnitaryPoints.tensorEquiv ℚ E A (FiniteAdeles ℚ)).toRingEquiv.trans
    (Algebra.TensorProduct.congr (finiteCoeffEquiv (E := E)) (AlgEquiv.refl :
      A ≃ₐ[E] A)).toRingEquiv

omit [IsTotallyReal E] in
private theorem finiteAdelicScalarEquiv_tmul (r : FiniteAdeles ℚ) (a : A) :
    finiteAdelicScalarEquiv (E := E) (r ⊗ₜ[ℚ] a) =
      finiteCoeffEquiv ((1 : E) ⊗ₜ[ℚ] r) ⊗ₜ[E] a := rfl

omit [IsScalarTower E F A] in
private theorem finiteAdelicScalarEquiv_involution (a : FiniteAdeles ℚ ⊗[ℚ] A) :
    finiteAdelicScalarEquiv (E := E) (D.rationalInvolution.baseChange (FiniteAdeles ℚ) a) =
      (sAf) (finiteAdelicScalarEquiv a) := by
  induction a using TensorProduct.inductionOn with
  | tmul r a =>
      rw [AlgebraInvolution.baseChange_tmul, finiteAdelicScalarEquiv_tmul,
        finiteAdelicScalarEquiv_tmul, AlgebraInvolution.baseChange_tmul]
      rfl
  | add x y hx hy => simp only [map_add, hx, hy]

omit [IsTotallyReal E] in
private theorem finiteAdelicScalarEquiv_unit (a : Aˣ) :
    Units.mapEquiv (finiteAdelicScalarEquiv (E := E) (A := A)).toMulEquiv
      (extendUnit (FiniteAdeles ℚ) a) = extendUnit Af a := by
  apply Units.ext
  change finiteAdelicScalarEquiv (E := E) ((1 : FiniteAdeles ℚ) ⊗ₜ[ℚ] (a : A)) =
    (1 : Af) ⊗ₜ[E] (a : A)
  rw [finiteAdelicScalarEquiv_tmul]
  change finiteCoeffEquiv (1 : E ⊗[ℚ] FiniteAdeles ℚ) ⊗ₜ[E] (a : A) = _
  rw [map_one]

local notation "sQ" => D.rationalInvolution
local notation "sAq" => (sQ).baseChange (FiniteAdeles ℚ)
local notation "g" => (sQ).underlyingUnit
local notation "atReal" => (sQ).diagonalPoints ℝ
local notation "atFinite" => (sQ).finiteAdelicDiagonal

set_option backward.isDefEq.respectTransparency false in
/-- Two rational Harris similitudes in the same stable real class and with the same
finite local unitary classes are conjugate by a finite adelic unitary element. -/
theorem isConj_finiteAdelic_of_stableReal_of_localUnitary
    (hD : D.IsDivision) {γ η : (sQ).similitudes}
    (hreal : KottwitzReal.IsStablyConjugate D (atReal γ) (atReal η))
    (hfinite : D.IsUnitaryConjAtEveryFinitePlace γ η) : IsConj (atFinite γ) (atFinite η) := by
  have hC : IsConj ((sQ).diagonalPoints ℂ γ) ((sQ).diagonalPoints ℂ η) := by
    unfold KottwitzReal.IsStablyConjugate at hreal
    simpa only [AlgebraInvolution.pointsMap_diagonalPoints] using hreal
  have hν := (sQ).multiplier_eq_of_isConj_diagonalPoints ℂ hC
  obtain ⟨d, hd, hc⟩ := D.exists_conj_commute_of_isConj_diagonalPoints hD ℂ hC
  have hg : g η = d⁻¹⁻¹ * g γ * d⁻¹ := by simpa only [inv_inv] using hd
  have hgram : Commute ((s).leftGram d⁻¹) (g γ) := by
    change Commute ((sQ).leftGram d⁻¹) (g γ)
    rw [AlgebraInvolution.leftGram, AlgebraInvolution.units_inv, ← mul_inv_rev]
    exact hc.inv_left
  have hv := D.exists_finiteAdelicUnitaryConjugator hD (g γ) d⁻¹ hgram (by
    intro v
    rw [← hg]
    exact hfinite v)
  obtain ⟨uE, huE, heE⟩ := hv
  rw [← hg] at heE
  let e := finiteAdelicScalarEquiv (E := E) (A := A)
  let eU := Units.mapEquiv e.toMulEquiv
  let u := eU.symm uE
  have hu : eU u = uE := eU.apply_symm_apply uE
  have huQ : u ∈ (sAq).unitary := by
    rw [AlgebraInvolution.mem_unitary_iff]
    apply e.injective
    rw [map_mul, map_one, show e ((sAq) (u : FiniteAdeles ℚ ⊗[ℚ] A)) =
      (sAf) (e (u : FiniteAdeles ℚ ⊗[ℚ] A)) from D.finiteAdelicScalarEquiv_involution _]
    have he : e (u : FiniteAdeles ℚ ⊗[ℚ] A) = (uE : Af ⊗[E] A) := congrArg Units.val hu
    rw [he]
    exact ((sAf).mem_unitary_iff uE).mp huE
  let c := (sAq).unitaryInclusion ⟨u, huQ⟩
  refine isConj_iff.mpr ⟨c⁻¹, ?_⟩
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · change u⁻¹ * extendUnit (FiniteAdeles ℚ) (g γ) * u⁻¹⁻¹ = extendUnit (FiniteAdeles ℚ) (g η)
    apply eU.injective
    rw [inv_inv, map_mul, map_mul, map_inv, hu]
    have h₁ : eU (extendUnit (FiniteAdeles ℚ) (g γ)) = extendUnit Af (g γ) :=
      finiteAdelicScalarEquiv_unit _
    have h₂ : eU (extendUnit (FiniteAdeles ℚ) (g η)) = extendUnit Af (g η) :=
      finiteAdelicScalarEquiv_unit _
    rw [h₁, h₂]
    exact heE
  · change (1 : (FiniteAdeles ℚ)ˣ)⁻¹ * ((sAq).multiplier (atFinite γ)) *
      (1 : (FiniteAdeles ℚ)ˣ)⁻¹⁻¹ = (sAq).multiplier (atFinite η)
    simp only [inv_one, one_mul, mul_one]
    exact congrArg (Units.map (algebraMap ℚ (FiniteAdeles ℚ)).toMonoidHom) hν

end Langlands.Shimura.CentralSimpleUnitaryData
