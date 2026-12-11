import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionEuler
import Langlands.Covering.KazhdanPatterson.KPSIntegerPowerDecompositionProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussPrimeSeries

/-! # Moduli with prescribed divisors and the fibres of the translates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Function
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open KTheory (NumberFieldPlace placeCompletion)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open KPRankTwoGaussFactor (mapPlaceUnit)
open HeckeDivisor (principalDivisor principalDivisor_mul principalDivisor_inv)
open scoped NumberField

attribute [local instance] trivialCoefficientAction

universe u

local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

section Divisors

variable {K : Type u} [Field K] [NumberField K] {S : Finset (FinitePlace K)}

/-- In the principal ideal case every divisor is, outside `S`, the divisor of a field unit. -/
theorem exists_principalDivisor_eq (hS : IsPrincipalIdealRing R[K, S]) (m : FinitePlace K →₀ ℤ) :
    ∃ b : Kˣ, ∀ w ∉ S, principalDivisor b w = m w := by
  classical
  choose π hπv hπw using fun (v : FinitePlace K) (hv : v ∉ S) =>
    SIntegerPowerDecomposition.exists_principalDivisor_eq_single S hS hv
  let ρ : FinitePlace K → Kˣ := fun v => if hv : v ∈ S then 1 else π v hv
  have hρ : ∀ v, ∀ w ∉ S, principalDivisor (ρ v) w = if v = w then 1 else 0 := by
    intro v w hw
    by_cases hv : v ∈ S
    · have hvw : v ≠ w := fun h => hw (h ▸ hv)
      simp [ρ, hv, hvw]
    · by_cases hvw : v = w
      · subst hvw
        simp [ρ, hv, hπv]
      · simp [ρ, hv, hvw, hπw v hv w hw (Ne.symm hvw)]
  refine ⟨∏ v ∈ m.support, ρ v ^ (m v), fun w hw => ?_⟩
  simp only [SIntegerPowerDecomposition.principalDivisor_prod,
    SIntegerPowerDecomposition.principalDivisor_zpow, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, hρ _ w hw, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finsupp.mem_support_iff]
  split_ifs with h
  · rfl
  · exact (not_not.mp h).symm

variable {n : ℕ}

/-- Two moduli of the same class have the same divisor outside `S`. -/
theorem principalDivisor_eq_of_class_eq {c₁ c₂ : KPGaussModulus K S n}
    (h : Quotient.mk (kpGaussModulusSetoid K S n) c₁ = Quotient.mk (kpGaussModulusSetoid K S n) c₂)
    {w : FinitePlace K} (hw : w ∉ S) :
    principalDivisor c₁.val w = principalDivisor c₂.val w := by
  have h' : (QuotientGroup.mk c₁.val : Kˣ ⧸ (kpGaussModulusUnits S n).map
      (Units.map (algebraMap R[K, S] K).toMonoidHom)) = QuotientGroup.mk c₂.val := Quotient.exact h
  obtain ⟨u, -, hu⟩ := QuotientGroup.eq.mp h'
  have hval : w.valuation K ((Units.map (algebraMap R[K, S] K).toMonoidHom u : Kˣ) : K) = 1 := by
    have h1 : w.valuation K ((u : R[K, S]) : K) ≤ 1 := (u : R[K, S]).2 w hw
    have h2 : w.valuation K (((u⁻¹ : R[K, S]ˣ) : R[K, S]) : K) ≤ 1 := ((u⁻¹ : R[K, S]ˣ) : R[K, S]).2 w hw
    have hmul : w.valuation K ((u : R[K, S]) : K) * w.valuation K (((u⁻¹ : R[K, S]ˣ) : R[K, S]) : K)
        = 1 := by
      rw [← map_mul]
      have : ((u : R[K, S]) : K) * (((u⁻¹ : R[K, S]ˣ) : R[K, S]) : K) = 1 :=
        congrArg (fun x : R[K, S] => (x : K)) u.mul_inv
      rw [this, map_one]
    change w.valuation K ((u : R[K, S]) : K) = 1
    by_contra hne
    have hlt : w.valuation K ((u : R[K, S]) : K) < 1 := lt_of_le_of_ne h1 hne
    have := mul_lt_one_of_lt_of_le hlt h2
    rw [hmul] at this
    exact lt_irrefl _ this
  have hpd : principalDivisor (Units.map (algebraMap R[K, S] K).toMonoidHom u) w = 0 := by
    have h := KPRankTwoGaussSummability.valuation_eq_exp_principalDivisor
      (Units.map (algebraMap R[K, S] K).toMonoidHom u) w
    rw [hval, ← WithZero.exp_zero, WithZero.exp_inj] at h
    omega
  have hc : c₂.val = c₁.val * Units.map (algebraMap R[K, S] K).toMonoidHom u := by
    rw [hu, mul_inv_cancel_left]
  rw [hc, principalDivisor_mul, Finsupp.add_apply, hpd, add_zero]

end Divisors

/-- The rational points `Q` of the inducing torus: the diagonal elements whose rational lifts lie
in `H̃_*`. -/
def rationalTorus {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
      (rootsOfUnity n K)) (S : Finset (FinitePlace K))
    (σ : RationalGL K 2 →* D.cocycle.Extension) : Subgroup (Fin 2 → Kˣ) :=
  (kpRankTwoWhittakerAdelicTorus D S).comap (σ.comp (diagonalMatrixUnits K))

theorem translate_inv_mul {K : Type u} [Field K] (t : Fin 2 → Kˣ) (c₁ c₂ : Kˣ) :
    (translate t c₁)⁻¹ * translate t c₂ = ![c₁ * c₂⁻¹, c₁⁻¹ * c₂] := by
  funext i
  apply Units.ext
  fin_cases i <;> simp [translate] <;> field_simp

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)
  (hc : ∀ v : KTheory.NumberFieldPlace K, (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K, Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot 3) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection 2 K))

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs
set_option hygiene false in
local notation "σ₀" => WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor

include hcoeff hTor in
/-- **Translates in a common fibre.** If two moduli have congruent divisors modulo `n` outside
`S`, their translates differ by a rational point of the inducing torus. -/
theorem translate_inv_mul_mem {S : Finset (FinitePlace K)}
    (y : (Fin 2 → Kˣ) → (D₀).RestrictedLocalCovers)
    (hy : ∀ γ, (D₀).coverMap (y γ) = σ₀ (diagonalMatrixUnits K γ)) (t : Fin 2 → Kˣ)
    (c₁ c₂ : KPGaussModulus K S n)
    (hdvd : ∀ w ∉ S, (n : ℤ) ∣ principalDivisor c₁.val w - principalDivisor c₂.val w) :
    (translate t c₁.val)⁻¹ * translate t c₂.val ∈ rationalTorus (D₀) S σ₀ := by
  change σ₀ (diagonalMatrixUnits K ((translate t c₁.val)⁻¹ * translate t c₂.val)) ∈
    kpRankTwoWhittakerAdelicTorus (D₀) S
  rw [translate_inv_mul]
  refine mem_adelicTorus_of_local hζ hc ρ hJ s hs hcoeff hTor y hy _ (fun v hv => ?_) ?_
  · exact KPRankTwoGaussPrime.mapPlaceUnit_isNthPower
      (mul_mem c₁.property.2 (inv_mem c₂.property.2)) (.inl v) hv
  · intro w hw i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, principalDivisor_mul,
        principalDivisor_inv, Finsupp.add_apply, Finsupp.neg_apply]
      simpa [sub_eq_add_neg] using hdvd w hw
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        principalDivisor_mul, principalDivisor_inv, Finsupp.add_apply, Finsupp.neg_apply]
      have h := (hdvd w hw).neg_right
      simpa [sub_eq_add_neg, add_comm] using h

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
