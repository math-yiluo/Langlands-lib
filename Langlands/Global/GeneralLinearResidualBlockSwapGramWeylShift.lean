import Langlands.Global.GeneralLinearResidualBlockSwapGramFubini
import Langlands.Global.GeneralLinearResidualBlockSwapGramTerms
import Langlands.Global.GeneralLinearResidualQuotientAlgebra
import Langlands.Analysis.GramCoordinate

/-! # The Weyl integrals in the two-block Gram formula -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped ComplexConjugate

namespace Langlands.Global.CuspidalPairEisenstein

open Langlands.Analysis Langlands.ComplexAnalysis

/-- A constant scalar contributes no residue. -/
theorem hasBlockSwapGramShift_const (w : ℂ) :
    HasBlockSwapGramShift (fun _ => w) (fun _ => w) False 1 := by
  have hm : Meromorphic (fun _ : ℂ => w) := fun z => MeromorphicAt.const _ _
  have ho (z : ℂ) : 0 ≤ meromorphicOrderAt (fun _ => w) z :=
    AnalyticAt.meromorphicOrderAt_nonneg analyticAt_const
  have h : IsBoundedContourContinuation (fun _ => w) (fun _ => w) False 1 :=
    ⟨le_rfl, hm, ⟨fun z _ _ => ho z, le_trans (WithTop.coe_le_coe.mpr (show (-1 : ℤ) ≤ 0 by decide)) (ho 1), not_lt.mpr (ho 1)⟩,
      fun _ _ => rfl, ⟨‖w‖, fun _ _ => ⟨analyticAt_const, le_rfl⟩⟩,
      fun _ _ => ⟨‖w‖, fun _ _ => le_rfl⟩⟩
  exact h.gramLine_shift ⟨1, _, hm, fun _ _ => rfl, HasRightQuotientGrowth.const w⟩

theorem hasGramLineInterchange_const {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] {g : X → ℂ} (hg : Integrable g ν) (a : ℝ) :
    HasGramLineInterchange ν (fun k _ => g k) a := by
  intro W hW C hC hdec
  have hw : Integrable (blockSwapGramLineValue W a) := by
    simpa only [show (fun _ : ℂ => (1 : ℂ)) = 1 from rfl, mul_one] using
      integrable_blockSwapGramLineValue (M := fun _ => 1) (fun _ => MeromorphicAt.const _ _)
        (B := 1) (fun _ _ => le_of_eq norm_one) hW hC hdec
  constructor
  · have hg' : Integrable (fun k => conj (g k)) ν :=
      hg.mono (Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun _ => le_of_eq (Complex.norm_conj _))
    simpa only [blockSwapGramLineValue, Pi.mul_apply, map_mul, mul_comm] using hg'.mul_prod hw
  · simp only [blockSwapGramLineValue, Pi.mul_apply, map_mul, integral_mul_const, integral_const_mul,
      integral_conj]

end Langlands.Global.CuspidalPairEisenstein

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry
open GeneralLinearStandardFamily (family blockIndex isIwasawaCompact_p isIwasawaCompact_p_blockIndex
  relativeBlockParameter)

variable (F : Type) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "B" => blockShape r t
local notation "C" => blockSwapTargetShape r t
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "A" => AdelicGroupPoints F G
local notation "fam" => family F N
local notation "I" => blockIndex F N B
local notation "J" => blockIndex F N C
local notation "P" => StandardParabolicFamily.P (family F N) I
local notation "Q" => StandardParabolicFamily.P (family F N) J

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin N) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

local notation "K" => standardCompactPoints F N
local notation "dK" => compactHaarProbability F G K
  (IsIwasawaCompact.isCompact (isIwasawaCompact_p_blockIndex F N C))
local notation "H" => (Fin 1 → ℝ)
local notation "V[" n "]" => EuclideanSpace ℝ (Fin n)

/-- One summand of the compact-height Gram integrand, including the target
measure normalization `cJ`, for the two-block source line. -/
def blockSwapGramWeylIntegrand
    (n : normalizerPoints (fam).i) (c : (fam).M J ⟶ (fam).M I) (ret : Q ⟶ (fam).M J)
    (φ : AdelicGL F N → ℂ) (test : A → ℂ) (σ : H)
    {m : ℕ} (roots : Fin m ≃ (fam).relativeSimpleRoots J) (cJ : ℂ)
    (source : V[1] → ℂ) (target : V[m] → ℂ) (k : K) (x : H) : ℂ :=
  let param := realToComplexParameter P (blockSwapLineCoordinates F r t σ) +
    imaginaryParameter F P (((2 * Real.pi) • blockSwapLineCoordinates F r t) x)
  let op := (isIwasawaCompact_p_blockIndex F N B).intertwiningOperator
    (isIwasawaCompact_p_blockIndex F N C) ((fam).iU I) ((fam).l I) ((fam).iU J)
    c ret n.val (blockSwapSchemeSection F r t φ) param
  conj (compactHeightSpectralCoefficient source σ x) *
    ((cJ * compactHeightLaplace target (fun j => -conj (complexParameterPairing F Q
      (weylParameter ((fam).l I) c ret param) ((fam).relativeCoroot J (roots j))))) *
      conj ((fam).inducingLeviPairingAt J op test k.val))

set_option maxHeartbeats 1500000 in
/-- For the swap class the weighted scalar is the Levi pairing. -/
theorem blockSwapGramWeylIntegrand_swap
    {n : normalizerPoints (fam).i} {c : (fam).M J ⟶ (fam).M I}
    {ret : Q ⟶ (fam).M J} {φ : AdelicGL F N → ℂ} {test : A → ℂ}
    {m : ℕ} {σ : H} {source : V[1] → ℂ} {target : V[m] → ℂ}
    (hn : (QuotientGroup.mk n : relativeWeylGroup (fam).i) = (blockSwapMatchingWeylIndex F r t).val)
    (hw : IsWeylConjugation ((fam).p I) ((fam).l I) ((fam).p J) ((fam).l J) n.val c)
    (hret : (fam).l J ≫ ret = 𝟙 ((fam).M J))
    (hφ : IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F ((fam).p I) ((fam).iU I) ((fam).l I))
      (blockSwapSchemeSection F r t φ))
    (roots : Fin m ≃ (fam).relativeSimpleRoots J) (cJ : ℂ) (k : K) (x : H) :
    let W := blockSwapContourWeight source target (fun j => (blockSwapWeylDirection F r t
      c ret (roots j) : ℂ))
    blockSwapGramWeylIntegrand F r t n c ret φ test σ roots cJ source target k x =
      cJ * blockSwapGramLineValue (W * blockSwapLeviPairingOnLine F r t φ test k.val) (σ 0) x := by
  simp only [blockSwapGramWeylIntegrand, blockSwapGramLineValue, Pi.mul_apply]
  rw [← blockSwapGramIntegrand_eq_contourWeight F r t n hn c ret hw hret φ hφ test k.val σ x
    roots source target]
  ring

set_option maxHeartbeats 1500000 in
/-- For the identity class the weighted scalar is independent of the spectral variable. -/
theorem blockSwapGramWeylIntegrand_one
    {n : normalizerPoints (fam).i} {c : (fam).M J ⟶ (fam).M I}
    {ret : Q ⟶ (fam).M J} {φ : AdelicGL F N → ℂ} {test : A → ℂ}
    {m : ℕ} {σ : H} {source : V[1] → ℂ} {target : V[m] → ℂ} (hrt : r = t)
    (hn : (QuotientGroup.mk n : relativeWeylGroup (fam).i) = 1)
    (hw : IsWeylConjugation ((fam).p I) ((fam).l I) ((fam).p J) ((fam).l J) n.val c)
    (hret : (fam).l J ≫ ret = 𝟙 ((fam).M J))
    (hφ : IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F ((fam).p I) ((fam).iU I) ((fam).l I))
      (blockSwapSchemeSection F r t φ))
    (roots : Fin m ≃ (fam).relativeSimpleRoots J) (cJ : ℂ) (k : K) (x : H) :
    let W := blockSwapContourWeight source target (fun j => (blockSwapWeylDirection F r t
      c ret (roots j) : ℂ))
    blockSwapGramWeylIntegrand F r t n c ret φ test σ roots cJ source target k x =
      cJ * blockSwapGramLineValue (W * (fun _ => (fam).inducingLeviPairingAt J
        (blockSwapSchemeSection F r t φ) test k.val)) (σ 0) x := by
  simp only [blockSwapGramWeylIntegrand, blockSwapGramLineValue, Pi.mul_apply]
  rw [blockSwapIdentityIntertwiningOperator_eq F r t hrt n hn c ret hw hret _ hφ,
    blockSwapLineCoordinates_vertical F r t]
  simp only [complexParameterPairing_blockSwapLine F r t c ret]
  rw [blockSwapContourWeight_eq_conj_coefficients source target _ σ x, map_mul,
    Complex.conj_conj]
  ring

set_option maxHeartbeats 2200000 in
/-- A common shift formula for the two possible matching Weyl classes. The
hypothesis `he` selects the scalar family associated to the chosen class. -/
theorem blockSwapGramWeylIntegrand_shift
    {n : normalizerPoints (fam).i} {c : (fam).M J ⟶ (fam).M I}
    {ret : Q ⟶ (fam).M J} {φ : AdelicGL F N → ℂ} {test : A → ℂ}
    {m : ℕ} {σ : H} {source : V[1] → ℂ} {target : V[m] → ℂ}
    (roots : Fin m ≃ (fam).relativeSimpleRoots J) (cJ : ℂ)
    (hs : ContDiff ℝ (⊤ : ℕ∞) source) (hss : HasCompactSupport source)
    (ht : ContDiff ℝ (⊤ : ℕ∞) target) (hts : HasCompactSupport target)
    {f : K → ℂ → ℂ} {M : ℂ → ℂ} {s : ℝ} {cond : Prop}
    (hf : HasGramLineInterchange dK f (σ 0))
    (hM : HasBlockSwapGramShift (fun z => ∫ k, f k z ∂dK) M cond s) (ha : s < σ 0)
    (he : ∀ k x, blockSwapGramWeylIntegrand F r t n c ret φ test σ roots cJ source target k x =
      cJ * blockSwapGramLineValue ((blockSwapContourWeight source target (fun j =>
        (blockSwapWeylDirection F r t c ret (roots j) : ℂ))) * f k) (σ 0) x) :
    let W := blockSwapContourWeight source target (fun j => (blockSwapWeylDirection F r t
      c ret (roots j) : ℂ))
    let Y := blockSwapGramWeylIntegrand F r t n c ret φ test σ roots cJ source target
    Integrable (fun k => ∫ x, Y k x) dK ∧
      (∫ k, ∫ x, Y k x ∂volume ∂dK) = cJ * ((∫ x, blockSwapGramLineValue (W * M) 0 x) +
        conj (W 1 * rightHalfPlanePoleNumerator M 1)) := by
  intro W Y
  let d := fun j => blockSwapWeylDirection F r t c ret (roots j)
  have hW : Continuous W :=
    (differentiable_blockSwapContourWeight hs.continuous hss ht.continuous hts _).continuous
  obtain ⟨B₀, hB₀, hdec⟩ := blockSwapContourWeight_uniform_decay hs hss ht hts d (σ 0) (σ 0) 2
  obtain ⟨hprod, hswap⟩ := hf W hW B₀ hB₀ hdec
  have hy : ∀ k, (∫ x, Y k x) = cJ * ∫ x, blockSwapGramLineValue (W * f k) (σ 0) x := by
    intro k
    unfold Y
    simp_rw [he]
    exact integral_const_mul _ _
  constructor
  · simp_rw [hy]
    exact hprod.integral_prod_left.const_mul cJ
  · simp_rw [hy]
    rw [integral_const_mul, hswap]
    exact congrArg (cJ * ·) (hM.2.2 (σ 0) ha hs hss ht hts d).2.2

end Langlands.Global.GeneralLinearResidual
