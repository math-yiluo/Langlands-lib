import Langlands.Global.GeneralLinearResidualQuotientAlgebra
import Langlands.Representation.NormalizedIntertwining.ShahidiNormalizedEvaluation
import Langlands.Global.RankinSelberg.ArchimedeanMellinPairPowerGrowth

/-! # Exponential strip bounds for rational families on the balanced line -/

noncomputable section
set_option autoImplicit false

namespace Langlands.LocalFactor.Archimedean

theorem HasStripExponentialGrowth.exp_linear (c : ℂ) :
    HasStripExponentialGrowth (fun z => Complex.exp (z * c)) := by
  intro a b
  let X := max |a| |b|
  refine ⟨Real.exp (X * |c.re|), |c.im|, 0, (Real.exp_pos _).le, abs_nonneg _,
    fun z ha hb _ => ?_⟩
  rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp, Complex.mul_re]
  have hz : |z.re| ≤ X := abs_le.mpr
    ⟨by dsimp [X]; linarith [neg_abs_le a, le_max_left |a| |b|],
     by dsimp [X]; linarith [le_abs_self b, le_max_right |a| |b|]⟩
  have h₁ := le_abs_self (z.re * c.re)
  have h₂ := neg_le_abs (z.im * c.im)
  rw [abs_mul] at h₁ h₂
  linarith [mul_le_mul_of_nonneg_right hz (abs_nonneg c.re)]

theorem HasStripExponentialGrowth.cpow_linear (x c : ℂ) (hx : x ≠ 0) :
    HasStripExponentialGrowth (fun z => x ^ (z * c)) := by
  convert HasStripExponentialGrowth.exp_linear (Complex.log x * c) using 1
  funext z
  rw [Complex.cpow_def_of_ne_zero hx, mul_left_comm]

end Langlands.LocalFactor.Archimedean

namespace Langlands.ComplexAnalysis

/-- A finite sum of fixed vectors with scalar coefficients of right quotient growth. -/
def IsQuotientCombination {V : Type*} [AddCommGroup V] [Module ℂ V] (f : ℂ → V) : Prop :=
  ∃ (d : ℕ) (h : Fin d → ℂ → ℂ) (w : Fin d → V),
    (∀ i, HasRightQuotientGrowth (h i)) ∧ ∀ z, f z = ∑ i, h i z • w i

end Langlands.ComplexAnalysis

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Plancherel
open LocalFactor.Archimedean (HasStripExponentialGrowth)
open Langlands.ComplexAnalysis
open private compactRestriction_of_shahidiFlat from
  Langlands.Representation.NormalizedIntertwining.ShahidiFlatNormalizedComparison

universe uF uV
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

private theorem balanced_mul (i : Fin 2) (z : ℂ) :
    balancedTwoBlockParameter z i = z * balancedTwoBlockParameter 1 i := by
  fin_cases i <;> simp [balancedTwoBlockParameter] <;> ring

theorem hasStripExponentialGrowth_regularEval_balanced (T : F.TopologicalData)
    (a : RegularFunction T (Fin 2)) :
    HasStripExponentialGrowth (fun z => regularEval T a (balancedTwoBlockParameter z)) := by
  let := T.topology
  obtain ⟨a, ha⟩ := a
  change a ∈ Algebra.adjoin ℂ (Set.range (unramifiedEvaluation (parameterNorms T (Fin 2)))) at ha
  change HasStripExponentialGrowth (fun z => a (parameterPoint T (balancedTwoBlockParameter z)))
  induction ha using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨x, rfl⟩ := hf
    let c := ∑ i, -(balancedTwoBlockParameter 1 i) * ((Real.log T.residueCardinality : ℂ) *
      (T.ord (x i : F.Carrier) : ℂ))
    convert HasStripExponentialGrowth.exp_linear c using 1
    funext z
    refine (parameterCharacter_apply_eq T (balancedTwoBlockParameter z) x).trans ?_
    unfold parameterExponential c
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [balanced_mul]
    ring
  | algebraMap r => exact HasStripExponentialGrowth.const r
  | add f g _ _ hf hg => exact hf.add hg
  | mul f g _ _ hf hg => exact hf.mul hg

local notation "T₀" => F.canonicalTopologicalData
private local instance : TopologicalSpace F.Carrier := (T₀).topology
private local instance : ValuativeRel F.Carrier := (T₀).valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := (T₀).localField
private local instance : IsTopologicalRing F.Carrier := isTopologicalRing T₀
private local instance : SecondCountableTopology F.Carrier := (T₀).secondCountableTopology
private local instance (r : ℕ) : NonarchimedeanGroup (GeneralLinear r F.Carrier) :=
  (T₀).generalLinearNonarchimedean r

variable {m n : ℕ}
  (π₀ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (m + 1) F.Carrier))
  (π₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n + 1) F.Carrier))

local notation "hm" => Nat.succ_pos m
local notation "hn" => Nat.succ_pos n
local notation "B₀" => Shahidi.twoBlocks (m + 1) (n + 1) hm hn
local notation "π" => Classification.twoBlockFactors hm hn π₀ π₁
local notation "τ" => Equiv.swap (0 : Fin 2) 1
local notation "π'" => permutedBlocks (T := T₀) (B := B₀) τ π
local notation "b" => balancedTwoBlockParameter
local notation "W" => PiTensorProduct ℂ (Shahidi.pairCarrier π₁ π₀)

local notation "B'" => permutedShape B₀ τ

set_option maxHeartbeats 1500000 in
private theorem growth_balancedTwist (q : (B').parabolic F.Carrier) :
    HasStripExponentialGrowth (fun z : ℂ =>
      (parabolicTwist T₀ B' (permutedParameter (B := B₀) τ (b z)) q : ℂ)) := by
  change HasStripExponentialGrowth (fun z : ℂ =>
    ((∏ i : Fin (B').length, (T₀).determinantComplexPower ((B').size i)
      ((permutedParameter (B := B₀) τ (b z)) i) ((B').leviProjection F.Carrier q i) : ℂˣ) : ℂ))
  simp only [Units.coe_prod, (T₀).determinantComplexPower_apply, permutedParameter]
  refine HasStripExponentialGrowth.finset_prod _ _ (fun i _ => ?_)
  conv => arg 1; ext z; rw [balanced_mul (τ⁻¹ i) z]
  exact HasStripExponentialGrowth.cpow_linear _ _
    (Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (Units.ne_zero _)))

set_option maxHeartbeats 2500000 in
/-- The compact chart has polynomial coefficients in the parameter characters.
Evaluation off the compact adds only the balanced parabolic twist. -/
theorem balancedNormalizedValue_quotientCombination
    (P : RationalFamily π π' id (permutedParameter (B := B₀) τ))
    (f : ∀ z : ℂ, (T₀).ShahidiSourceSpace hm hn z π₀.representation π₁.representation)
    (hf : IsFlatShahidiSourceFamily m n π₀.representation π₁.representation f)
    (g : GeneralLinear (m + 1 + (n + 1)) F.Carrier) :
    IsQuotientCombination (fun z => balancedNormalizedValue π₀ π₁ P z g (f z)) := by
  let f' (z : ℂ) := (balancedShahidiSourceEquiv T₀ hm hn π₀ π₁ z).symm (f z)
  obtain ⟨d, a, v, hv⟩ := P.chartNumerator_polynomial (compactRestriction (f' 0))
  obtain ⟨q, hq, k, hk, rfl⟩ := exists_parabolic_mul_maximalCompact T₀ B' g
  let q' : (B').parabolic F.Carrier := ⟨q, hq⟩
  let χ (z : ℂ) : ℂ := parabolicTwist T₀ B' (permutedParameter (B := B₀) τ (b z)) q'
  let E : CompactChart T₀ B' π' →ₗ[ℂ] W :=
    ((balancedShahidiTargetTensorEquiv T₀ hm hn π₀ π₁ 0).toLinearMap.comp
      (inducingAction π' 0 q')).comp (LinearMap.proj ⟨k, hk⟩)
  refine ⟨d, fun i z => χ z * regularEval T₀ (a i) (b z), fun i => E (v i), ?_, fun z => ?_⟩
  · intro i
    exact HasRightQuotientGrowth.of_strip ((growth_balancedTwist q').mul
      (hasStripExponentialGrowth_regularEval_balanced T₀ (a i)))
  · let u := P.num (b z) (f' z)
    have hu : compactRestriction u = ∑ i, regularEval T₀ (a i) (b z) • v i := by
      refine (P.chart (b z) (f' z)).trans ?_
      rw [compactRestriction_of_shahidiFlat π₀ π₁ f hf z]
      exact hv ⟨parameterPoint T₀ (b z), Set.mem_univ _⟩
    have he : balancedShahidiTargetEvaluation π₀ π₁ z (q * k) u =
        χ z • E (compactRestriction u) := by
      change (T₀).shahidiTargetEval hm hn z π₀.representation π₁.representation
          (balancedShahidiTargetEquiv T₀ hm hn π₀ π₁ z u) (q'.val * k) = _
      rw [balancedShahidiTargetEquiv_eval, balancedShahidiTargetTensorEquiv_apply_eq π₀ π₁ z 0,
        inducedEval_parabolic_mul, inducingAction_eq 0 (permutedParameter (B := B₀) τ (b z))]
      simp only [Pi.zero_apply, sub_zero, LinearMap.smul_apply, map_smul]
      rfl
    change balancedShahidiTargetEvaluation π₀ π₁ z (q * k) u = _
    rw [he, hu, map_sum, Finset.smul_sum]
    simp only [map_smul, smul_smul]

end Langlands.NormalizedIntertwining
