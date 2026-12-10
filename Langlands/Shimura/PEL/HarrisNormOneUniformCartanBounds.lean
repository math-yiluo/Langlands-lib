import Langlands.Analysis.ExponentialPhaseChambers
import Langlands.Shimura.PEL.HarrisNormOneCartanChamberBounds
import Langlands.Shimura.PEL.HarrisNormOneConcreteCartanCoordinates

/-! # Uniform tempered character estimates on bounded Cartan phases -/

noncomputable section

open Algebra Matrix MeasureTheory NumberField Set
open Langlands.Analysis
open scoped Classical Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace Langlands.Shimura.KottwitzReal

private abbrev PhaseWall {V : Type*} {n : ℕ} (weights : V → Fin n → ℤ) :=
  {p : V × Fin n × Fin n // p.2.1 ≠ p.2.2 ∧ weights p.1 p.2.1 = weights p.1 p.2.2}

private instance {V : Type*} [Fintype V] {n : ℕ} (weights : V → Fin n → ℤ) :
    Fintype (PhaseWall weights) :=
  Fintype.ofFinite _

private def weightedPhase {V : Type*} {n : ℕ} (weights : V → Fin n → ℤ)
    (z : V → Fin n → ℂ) (a : V → Fin n → ℝ) (t : ℝ) (v : V) (i : Fin n) : ℂ :=
  (Real.exp (weights v i * t) : ℂ) * (z v i * Complex.exp ((a v i : ℂ) * Complex.I))

private theorem exp_phase_sub_eq_one_iff (x y : ℝ) :
    Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) = 1 ↔
      Complex.exp ((x : ℂ) * Complex.I) = Complex.exp ((y : ℂ) * Complex.I) := by
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, div_eq_iff (Complex.exp_ne_zero _), one_mul]

private theorem weightedPhase_injective_iff {V : Type*} {n : ℕ} (weights : V → Fin n → ℤ)
    (z : V → Fin n → ℂ) (hnorm : ∀ v i, ‖z v i‖ = 1)
    (hsame : ∀ v i j, weights v i = weights v j → z v i = z v j)
    (a : V → Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    (∀ v, Function.Injective (weightedPhase weights z a t v)) ↔
      ∀ p : PhaseWall weights,
        Complex.exp (((a p.val.1 p.val.2.1 - a p.val.1 p.val.2.2 : ℝ) : ℂ) * Complex.I) ≠ 1 := by
  have hnorm' (v : V) (i : Fin n) :
      ‖weightedPhase weights z a t v i‖ = Real.exp (weights v i * t) := by
    rw [weightedPhase, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, hnorm, mul_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hphase (v : V) (i j : Fin n) (h : weights v i = weights v j) :
      weightedPhase weights z a t v i = weightedPhase weights z a t v j ↔
        Complex.exp ((a v i : ℂ) * Complex.I) = Complex.exp ((a v j : ℂ) * Complex.I) := by
    simp only [weightedPhase, h, hsame v i j h]
    have he : (Real.exp (weights v j * t) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hz : z v j ≠ 0 := by
      intro hz
      simpa [hz] using hnorm v j
    exact ⟨fun h' => mul_left_cancel₀ hz (mul_left_cancel₀ he h'), fun h' => by rw [h']⟩
  constructor
  · intro hinj ⟨⟨v, i, j⟩, hij, heq⟩ h
    exact hij (hinj v ((hphase v i j heq).mpr ((exp_phase_sub_eq_one_iff _ _).mp h)))
  · intro h v i j hij
    have hab := congrArg norm hij
    rw [hnorm', hnorm'] at hab
    have heq : weights v i = weights v j := by
      exact_mod_cast mul_right_cancel₀ ht.ne' (Real.exp_injective hab)
    by_contra hi
    exact h ⟨(v, i, j), hi, heq⟩ ((exp_phase_sub_eq_one_iff _ _).mpr ((hphase v i j heq).mp hij))

private def phaseDifference {V : Type*} {n m : ℕ} {weights : V → Fin n → ℤ}
    (a : (Fin m → ℝ) →ₗ[ℝ] (V → Fin n → ℝ)) (p : PhaseWall weights) :
    (Fin m → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun x := a x p.val.1 p.val.2.1 - a x p.val.1 p.val.2.2
      map_add' x y := by
        simp only [map_add, Pi.add_apply]
        ring
      map_smul' c x := by simp [Pi.smul_apply, mul_sub] }

private theorem phaseDifference_lt {V : Type*} {n m : ℕ} {weights : V → Fin n → ℤ}
    (a : (Fin m → ℝ) →ₗ[ℝ] (V → Fin n → ℝ)) (x : Fin m → ℝ)
    (hx : ∀ v i, |a x v i| < 2 * Real.pi) (p : PhaseWall weights) :
    |phaseDifference a p x| < 2 * (2 * Real.pi) := by
  change |a x p.val.1 p.val.2.1 - a x p.val.1 p.val.2.2| < _
  exact (abs_sub _ _).trans_lt (by linarith [hx p.val.1 p.val.2.1, hx p.val.1 p.val.2.2])

private def phaseBox (m : ℕ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ (fun _ => Icc (-(2 * Real.pi)) (2 * Real.pi))

private theorem isCompact_phaseBox (m : ℕ) : IsCompact (phaseBox m) :=
  isCompact_univ_pi fun _ => isCompact_Icc

private theorem mem_phaseBox {m : ℕ} {x : Fin m → ℝ} (hx : ∀ i, |x i| < 2 * Real.pi) :
    x ∈ phaseBox m :=
  fun i _ => ⟨(abs_lt.mp (hx i)).1.le, (abs_lt.mp (hx i)).2.le⟩

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)
  {J : Type} [Fintype J] [DecidableEq J] (re : (E →+* ℝ) ≃ J)

local notation "n" => (r + 2)
local notation "I" => E →+* ℝ
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "ρ" => normOneMatrixRealization D C
local notation "δ" => normOneConjugatedMatrixRealization D C
local notation "exp₁" => harrisNormOneMatrixExponential D C
local notation "s" => harrisNormOneWittCoordinates r C.distinguished
local notation "k" => rankOneVandermondeWeights r C.distinguished
local notation "W(" Θ ", " g ")" =>
  Real.sqrt (harrisAbsoluteWeylDiscriminant D C (Subtype.val g)) * ‖Θ (Subtype.val g)‖

section Elliptic

variable {m : ℕ} (e₀ : Fin m ≃ J × Fin (r + 2))

local notation "τ" => fun x => exp₁ (harrisNormOneEllipticGenerator D C re e₀ x)

/-- The weighted character is uniformly bounded on the regular elliptic Cartan with
each angular coordinate in `(-2π, 2π)`. -/
def HarrisNormOneUniformEllipticBoundStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), μ.IsHaarMeasure →
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (Θ : G → ℂ),
    P.IsTempered μ → HasCentralCharacter σ P.linearAction χ⁻¹ →
    P.IsRegularCharacterFunction μ χ Θ →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Fin m → ℝ, (∀ i, |x i| < 2 * Real.pi) →
      IsRegularSemisimple D C (τ x).val → W(Θ, (τ x)) ≤ B

theorem harrisNormOneUniformEllipticBound : HarrisNormOneUniformEllipticBoundStatement D C re e₀ := by
  intro χ μ hμ P Θ hP hχ hΘ
  let a : (Fin m → ℝ) →ₗ[ℝ] (I → Fin n → ℝ) :=
    { toFun x v i := x (e₀.symm (re v, i))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let weights : I → Fin n → ℤ := fun _ _ => 0
  let z (x : Fin m → ℝ) (v : I) (i : Fin n) := Complex.exp ((a x v i : ℂ) * Complex.I)
  have hz (x : Fin m → ℝ) : δ 1 (τ x) = fun v => diagonal (z x v) :=
    harrisNormOneEllipticExponential_diagonal D C re e₀ x
  have hreg (x : Fin m → ℝ) :
      IsRegularSemisimple D C (τ x).val ↔
        ∀ p : PhaseWall weights, Complex.exp ((phaseDifference a p x : ℂ) * Complex.I) ≠ 1 := by
    rw [isRegularSemisimple_iff_injective_normOneDiagonal D C (τ x) 1 (z x) (hz x)]
    have hphase (v : I) : weightedPhase weights (fun _ _ => 1) (a x) 1 v = z x v := by
      funext i
      simp [weightedPhase, weights, z]
    change (∀ v, Function.Injective (z x v)) ↔ ∀ p : PhaseWall weights,
      Complex.exp (((a x p.val.1 p.val.2.1 - a x p.val.1 p.val.2.2 : ℝ) : ℂ) * Complex.I) ≠ 1
    simpa only [hphase] using
      weightedPhase_injective_iff weights (fun _ _ => 1) (by simp) (fun _ _ _ _ => rfl)
        (a x) zero_lt_one
  obtain ⟨U, hU, hcover⟩ := exponentialPhaseChambers (phaseDifference a (weights := weights))
  have hbound (j : PhaseWall weights → ↥(Finset.Icc (-2 : ℤ) 1)) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ U j ∩ phaseBox m, W(Θ, (τ x)) ≤ B := by
    by_cases hj : (U j).Nonempty
    · have hregU (x : Fin m → ℝ) (hx : x ∈ U j) : IsRegularSemisimple D C (τ x).val :=
        (hreg x).mpr fun p => ((hcover x).mpr ⟨j, hx⟩ p).2
      simpa only [one_mul] using
        harrisNormOneEllipticChamberBound D C χ μ hμ P Θ hP hχ hΘ m
          (harrisNormOneEllipticGenerator D C re e₀) 1 1 z
          (harrisNormOneEllipticGenerator_commute D C re e₀)
          (fun x => by rw [map_one]; exact Commute.one_left _)
          (fun x => by simpa only [one_mul] using hz x)
          (U j) (phaseBox m) (hU j).1 (hU j).2.isPreconnected hj (isCompact_phaseBox m)
          (fun x hx => by simpa only [one_mul] using hregU x hx)
    · exact ⟨0, le_rfl, fun x hx => (hj ⟨x, hx.1⟩).elim⟩
  choose B hB hbound using hbound
  refine ⟨∑ j, B j, Finset.sum_nonneg (fun j _ => hB j), fun x hx hr => ?_⟩
  obtain ⟨j, hj⟩ := (hcover x).mp fun p =>
    ⟨phaseDifference_lt a x (fun v i => hx (e₀.symm (re v, i))) p, (hreg x).mp hr p⟩
  exact (hbound j x ⟨hj, mem_phaseBox hx⟩).trans
    (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ j))

end Elliptic

section Split

variable {m : ℕ} (e₀ : Fin (m + 1) ≃ J × Fin (r + 2))

local notation "X" => harrisNormOneSplitGenerator D C re e₀
local notation "a" => harrisNormOneSplitAngles D C re e₀

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [Fintype J] in
private theorem splitAngles_lt (x : Fin m → ℝ) (hx : ∀ i, |x i| < 2 * Real.pi) :
    ∀ v i, |a x v i| < 2 * Real.pi := by
  have hcons (i : Fin (m + 1)) : |(Fin.cons 0 x : Fin (m + 1) → ℝ) i| < 2 * Real.pi := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Real.pi_pos]
    · simpa only [Fin.cons_succ] using hx j
  intro v i
  change |harrisSplitCartanPhases (r := r) (re C.distinguished)
    (harrisCartanParameterReindex e₀ (Fin.cons 0 x)) (re v) i| < _
  simp only [harrisSplitCartanPhases_apply, harrisCartanParameterReindex_apply]
  split <;> exact hcons _

/-- For each fixed Witt diagonal translate with unit-modulus entries agreeing on
equal-weight lines, the weighted character is uniformly polynomially bounded on
the regular positive split family with bounded phase angles. -/
def HarrisNormOneUniformSplitBoundStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), μ.IsHaarMeasure →
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (Θ : G → ℂ),
    P.IsTempered μ → HasCentralCharacter σ P.linearAction χ⁻¹ →
    P.IsRegularCharacterFunction μ χ Θ →
    e₀ 0 = (re C.distinguished, 0) →
    ∀ (b : G₁) (z : I → Fin n → ℂ), (δ s b = fun v => diagonal (z v)) →
      (∀ v i, ‖z v i‖ = 1) → (∀ v i j, k v i = k v j → z v i = z v j) →
      ∃ (B : ℝ) (N : ℕ), 0 ≤ B ∧ ∀ t : ℝ, 0 < t → ∀ x : Fin m → ℝ,
        (∀ i, |x i| < 2 * Real.pi) →
        IsRegularSemisimple D C (b * exp₁ (X (Fin.cons t x))).val →
        W(Θ, (b * exp₁ (X (Fin.cons t x)))) ≤ B * (1 + t) ^ N

theorem harrisNormOneUniformSplitBound : HarrisNormOneUniformSplitBoundStatement D C re e₀ := by
  intro χ μ hμ P Θ hP hχ hΘ he b z hb hnorm hsame
  let τ (y : Fin (m + 1) → ℝ) := b * exp₁ (X y)
  let q (v : I) (i : Fin n) (x : Fin m → ℝ) := z v i * Complex.exp ((a x v i : ℂ) * Complex.I)
  have hq (v : I) (i : Fin n) : Continuous (q v i) := by
    have hlin : Continuous (fun x => a x v i) :=
      ((LinearMap.proj i).comp ((LinearMap.proj v).comp a)).continuous_of_finiteDimensional
    exact continuous_const.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hlin).mul continuous_const))
  have hreg (t : ℝ) (ht : 0 < t) (x : Fin m → ℝ) :
      IsRegularSemisimple D C (τ (Fin.cons t x)).val ↔
        ∀ p : PhaseWall k, Complex.exp ((phaseDifference a p x : ℂ) * Complex.I) ≠ 1 := by
    rw [isRegularSemisimple_iff_injective_normOneDiagonal D C _ s _
      (harrisNormOneSplitPoint_diagonal D C re e₀ he b z hb t x)]
    exact weightedPhase_injective_iff k z hnorm hsame (a x) ht
  obtain ⟨hshift, hzero⟩ := harrisNormOneConcreteSplitCartan D C re e₀ he b z hb
  have hdim : m + 1 = Fintype.card I * (r + 2) := by
    have hcard := Fintype.card_congr e₀
    simpa only [Fintype.card_fin, Fintype.card_prod, ← Fintype.card_congr re] using hcard
  obtain ⟨U, hU, hcover⟩ := exponentialPhaseChambers (phaseDifference a (weights := k))
  have hbound (j : PhaseWall k → ↥(Finset.Icc (-2 : ℤ) 1)) :
      ∃ (B : ℝ) (N : ℕ), 0 ≤ B ∧ ∀ t : ℝ, 0 < t → ∀ x ∈ U j ∩ phaseBox m,
        W(Θ, (τ (Fin.cons t x))) ≤ B * (1 + t) ^ N := by
    by_cases hj : (U j).Nonempty
    · exact harrisNormOneSplitChamberBound D C re χ μ hμ P Θ hP hχ hΘ m X b s q hdim
        (harrisNormOneSplitGenerator_injective D C re e₀)
        (harrisNormOneSplitGenerator_commute D C re e₀)
        (harrisNormOneSplitGenerator_commute_translate D C re e₀ b z hb)
        hshift (harrisNormOneBoost_diagonal D C re) hzero hq
        (U j) (phaseBox m) (hU j).1 (hU j).2.isPreconnected hj (isCompact_phaseBox m)
        (fun t ht x hx => (hreg t ht x).mpr fun p => ((hcover x).mpr ⟨j, hx⟩ p).2)
    · exact ⟨0, 0, le_rfl, fun _ _ x hx => (hj ⟨x, hx.1⟩).elim⟩
  choose B N hB hbound using hbound
  refine ⟨∑ j, B j, Finset.univ.sup N, Finset.sum_nonneg (fun j _ => hB j), fun t ht x hx hr => ?_⟩
  obtain ⟨j, hj⟩ := (hcover x).mp fun p =>
    ⟨phaseDifference_lt a x (splitAngles_lt D C re e₀ x hx) p, (hreg t ht x).mp hr p⟩
  refine (hbound j t ht x ⟨hj, mem_phaseBox hx⟩).trans (mul_le_mul ?_ ?_ (by positivity) ?_)
  · exact Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ j)
  · exact pow_le_pow_right₀ (by linarith) (Finset.le_sup (Finset.mem_univ j))
  · exact Finset.sum_nonneg fun j _ => hB j

end Split

end Langlands.Shimura.KottwitzReal
