import Langlands.Global.GeneralLinearResidualBlockSwapGramWeylShift
import Langlands.Global.GeneralLinearResidualBlockSwapImaginaryBound
import Langlands.Global.AdelicNormOneInducedGramBound

/-! # The Weyl sum for the two-block Gram shift -/

noncomputable section

open MeasureTheory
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

local notation "K₀" => standardCompactPoints F N
local notation "dK" => compactHaarProbability F G K₀
  (IsIwasawaCompact.isCompact (isIwasawaCompact_p_blockIndex F N C))
local notation "H" => (Fin 1 → ℝ)
local notation "V[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "Kinf" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G)) K₀
local notation "std" => MatrixRepresentation.standard (Fin N) 𝕜
local notation "dM" => normOneRationalQuotientHaarMeasure F (StandardParabolicFamily.M (family F N) J)
local notation "res" => StandardParabolicFamily.normOneInducedRestriction (family F N) J (K := K₀)

/-- The compact average of the identity term before taking the Fourier transform. -/
def blockSwapIdentityPairing (φ : AdelicGL F N → ℂ) (test : A → ℂ) : ℂ :=
  ∫ k : K₀, (fam).inducingLeviPairingAt J (blockSwapSchemeSection F r t φ) test k.val ∂dK

set_option maxHeartbeats 2300000 in
/-- At equal ranks the identity pairing is integrable over the compact group
by square integrability of both cuspidal restrictions to the same Levi. -/
theorem integrable_blockSwapIdentityPairing [Fintype (relativeWeylGroup (fam).i)]
    (hrt : r = t) {φ : AdelicGL F N → ℂ} {test : A → ℂ}
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom)
    (hφ : (fam).IsAutomorphicOn hs Kinf std I (blockSwapSchemeSection F r t φ))
    (hcφ : (fam).IsCuspidalAlong I (blockSwapSchemeSection F r t φ))
    (ht : (fam).IsAutomorphicOn hs Kinf std J test) (hc : (fam).IsCuspidalAlong J test) :
    Integrable (fun k : K₀ => (fam).inducingLeviPairingAt J
      (blockSwapSchemeSection F r t φ) test k.val) dK := by
  have hIJ : I = J :=
    congrArg (blockIndex F N) (blockSwapTargetShape_eq_source_of_eq r t hrt).symm
  rw [hIJ] at hφ hcφ
  have hρ : IsClosedSubgroup std := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  let : IsFiniteMeasure dM := connectedReductiveFiniteVolume F ((fam).M J)
    ((fam).isCompatible J).levi.isConnectedReductive
  have hs₁ := memLp_blockSwapTest_of_cuspidal F r t std (by omega) hs hρ hφ hcφ
  have hs₂ := memLp_blockSwapTest_of_cuspidal F r t std (by omega) hs hρ ht hc
  have hi : Integrable (fun y => res (blockSwapSchemeSection F r t φ) y * conj (res test y))
      ((dK).prod dM) := hs₁.integrable_mul hs₂.star
  simpa only [StandardParabolicFamily.inducingLeviPairingAt, StandardParabolicFamily.leviPairing,
    StandardParabolicFamily.leviPairingIntegrand, StandardParabolicFamily.normOneInducedRestriction,
    map_comp_apply_of_hom] using hi.integral_prod_left

set_option maxHeartbeats 4400000 in
/-- Moving all matching Weyl integrals to the imaginary axis contributes a
single possible residue, indexed by the block swap. -/
theorem blockSwapGramWeylSum_shift [Fintype (relativeWeylGroup (fam).i)]
    {φ : AdelicGL F N → ℂ} {test : A → ℂ} {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom)
    (hφ : (fam).IsAutomorphicOn hs Kinf std I (blockSwapSchemeSection F r t φ))
    (hcφ : (fam).IsCuspidalAlong I (blockSwapSchemeSection F r t φ))
    (ht : (fam).IsAutomorphicOn hs Kinf std J test) (hc : (fam).IsCuspidalAlong J test)
    {b m : ℕ} (e : Fin b ≃ (fam).LeviMatchingWeylIndex I J)
    (n : Fin b → normalizerPoints (fam).i) (c : Fin b → ((fam).M J ⟶ (fam).M I))
    (ret : Fin b → (Q ⟶ (fam).M J))
    (hn : ∀ w, (e w).val = (QuotientGroup.mk (n w) : relativeWeylGroup (fam).i))
    (hw : ∀ w, IsWeylConjugation ((fam).p I) ((fam).l I) ((fam).p J) ((fam).l J) (n w).val (c w))
    (hr : ∀ w, (fam).l J ≫ ret w = 𝟙 ((fam).M J))
    (roots : Fin m ≃ (fam).relativeSimpleRoots J) (cJ : ℂ)
    {σ : H} {source : V[1] → ℂ} {target : V[m] → ℂ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) source) (hus : HasCompactSupport source)
    (hv : ContDiff ℝ (⊤ : ℕ∞) target) (hvs : HasCompactSupport target)
    {M : ℂ → ℂ} {s : ℝ} {cond : Prop}
    (hf : HasGramLineInterchange dK (fun k : K₀ => blockSwapLeviPairingOnLine F r t φ test k.val) (σ 0))
    (hM : HasBlockSwapGramShift (blockSwapCompactLeviPairingOnLine F r t φ test) M cond s)
    (ha : s < σ 0) :
    let i := e.symm (blockSwapMatchingWeylIndex F r t)
    let W := fun w => blockSwapContourWeight source target (fun j =>
      (blockSwapWeylDirection F r t (c w) (ret w) (roots j) : ℂ))
    let A₀ := fun w => if w = i then M else fun _ => blockSwapIdentityPairing F r t φ test
    let Y := fun w => blockSwapGramWeylIntegrand F r t (n w) (c w) (ret w) φ test σ roots cJ source target
    (∫ k, ∑ w, ∫ x, Y w k x ∂volume ∂dK) =
      cJ * ((∑ w, ∫ x, blockSwapGramLineValue (W w * A₀ w) 0 x) +
        conj (W i 1 * rightHalfPlanePoleNumerator M 1)) := by
  intro i W A₀ Y
  let R := conj (W i 1 * rightHalfPlanePoleNumerator M 1)
  have he (w : Fin b) : Integrable (fun k => ∫ x, Y w k x) dK ∧
      (∫ k, ∫ x, Y w k x ∂volume ∂dK) = cJ * ((∫ x, blockSwapGramLineValue (W w * A₀ w) 0 x) +
        if w = i then R else 0) := by
    by_cases h : w = i
    · subst w
      have hni : (QuotientGroup.mk (n i) : relativeWeylGroup (fam).i) =
          (blockSwapMatchingWeylIndex F r t).val := by rw [← hn, show e i = _ from e.apply_symm_apply _]
      simp only [A₀, ite_true]
      exact blockSwapGramWeylIntegrand_shift F r t roots cJ hu hus hv hvs hf hM ha
        (blockSwapGramWeylIntegrand_swap F r t hni (hw i) (hr i) hφ.1 roots cJ)
    · have hne : e w ≠ blockSwapMatchingWeylIndex F r t := fun h' => h (e.eq_symm_apply.mpr h')
      obtain ⟨hrt, h1⟩ := (blockSwapMatchingWeylIndex_eq_or_one F r t (e w)).resolve_left hne
      have hnw := (hn w).symm.trans h1
      have hg := integrable_blockSwapIdentityPairing F r t hrt hs hφ hcφ ht hc
      have hC := hasBlockSwapGramShift_const (blockSwapIdentityPairing F r t φ test)
      have hshift := blockSwapGramWeylIntegrand_shift F r t (φ := φ) (test := test) roots cJ
        hu hus hv hvs (hasGramLineInterchange_const hg (σ 0)) hC (hM.1.1.trans_lt ha)
        (blockSwapGramWeylIntegrand_one F r t hrt hnw (hw w) (hr w) hφ.1 roots cJ)
      simpa only [A₀, ite_eq_right h, hC.2.1 id, mul_zero, map_zero] using hshift
  rw [integral_finsetSum _ (fun w _ => (he w).1)]
  simp_rw [fun w => (he w).2]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq' _ i]
  simp only [Finset.mem_univ, ite_true, R]

end Langlands.Global.GeneralLinearResidual
