import Langlands.Global.GeneralLinearResidualBlockSwapDatumSection
import Langlands.Automorphic.GeneralLinearCuspidalDatumAbsolutePacketBound
import Langlands.Automorphic.GeneralLinearCuspidalDatumPacketL2Pairing

/-! # Restriction of cuspidal datum packets to the centred two-block line -/

noncomputable section
open MeasureTheory
open scoped NNReal
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate InnerProductSpace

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
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "A" => AdelicGroupPoints F G
local notation "fam" => family F N
local notation "I" => blockIndex F N B

attribute [local instance] Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearIsAffine Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearLocallyOfFiniteType
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono

open Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
open CompletionPadic (padicField)
open Correspondence (sphericalSubgroup)
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
open CuspidalPairPoles (IsTrivialOnSplitCentre)
local notation "hGL" => isConnectedReductive_generalLinear F (Fin N)
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)
local notation "M" => (r + t + 1)


open GeneralLinearGroupPoints
open RankinSelbergGlobal.Unfolding (rationalSubgroupEquiv adelicEquiv_rationalSubgroupEquiv)
open Langlands.GeneralLinear (BlockShape)
local notation "D" => blockSwapRanks r t
local notation "hsum" => blockSwapRanks_sum r t
local notation "E" => blockSwapLineCoordinates F r t
local notation "hI₀" => isIwasawaCompact_p_blockIndex F N B
local notation "V" => EuclideanSpace ℝ (Fin 1)
local notation "πD" => cuspidalDatumCentreProjection D
local notation "ht" => cuspidalDatumHeight D hsum
local notation "e" => adelicHomeomorph F N

/-- The sum-zero height vector with prescribed first coordinate. -/
def blockSwapHeightEmbedding : V →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.pi fun i => if i = 0 then (EuclideanSpace.proj 0).toLinearMap else -(EuclideanSpace.proj 0).toLinearMap

theorem blockSwapHeightEmbedding_injective : Function.Injective blockSwapHeightEmbedding := by
  intro u v h
  ext i
  fin_cases i
  exact congrFun h 0

theorem blockSwapCentreProjection_snd (x : Fin 2 → ℝ) : (πD x) 1 = -(πD x) 0 := by
  simp only [cuspidalDatumCentreProjection, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  have h : ((↑((D) 0 + 1) : ℝ) + ↑((D) 1 + 1)) ≠ 0 := by positivity
  field_simp
  ring

private theorem blockSwapCentreProjection_fst (g : A) :
    πD (ht (e g)) 0 = (hI₀).mellinHeightCoordinates E g 0 := by
  have h (C : BlockShape N) (hc : C = cuspidalDatumShape D hsum)
      (i : Fin C.length) (hi : i.val = 0) :
      πD (ht (e g)) 0 = realParameterPairing F ((fam).P (blockIndex F N C))
        (relativeBlockParameter F C i) ((isIwasawaCompact_p_blockIndex F N C).height g) := by
    subst C
    have hi' : (i : Fin 2) = (0 : Fin 2) := Fin.ext hi
    subst i
    exact cuspidalDatumCentreProjection_height (d := D) (hd := hsum)
      (isIwasawaCompact_p_blockIndex F N _) g 0
  rw [h B (cuspidalDatumShape_blockSwapRanks r t).symm (firstBlock r t) rfl]
  simp only [IsIwasawaCompact.mellinHeightCoordinates, WithLp.ofLp_toLp,
    blockSwapLineCoordinates, LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.single_eq_same,
    one_smul]

theorem blockSwapCentreProjection_height (g : A) :
    πD (ht (e g)) = blockSwapHeightEmbedding ((hI₀).mellinHeightCoordinates E g) := by
  funext i
  fin_cases i
  · exact blockSwapCentreProjection_fst F r t g
  · exact (blockSwapCentreProjection_snd r t _).trans
      (congrArg Neg.neg (blockSwapCentreProjection_fst F r t g))

private theorem datumPacket_eq_periodization {φ : AdelicGL F N → ℂ}
    (hφ : ∀ q ∈ (cuspidalDatumShape D hsum).parabolic F, ∀ x : AdelicGL F N,
      φ (AdelicGL.rational F N q * x) = φ x) (h : (Fin 2 → ℝ) → ℂ) (g : A) :
    cuspidalDatumPacket D hsum φ h (e g) = parabolicRationalPeriodization ((fam).p I)
      (fun x => φ (e x) * h (πD (ht (e x)))) g := by
  rw [← cuspidalDatumShape_blockSwapRanks r t]
  let χ := GeneralLinearStandardFamily.parabolicCosetsEquiv (F := F) (cuspidalDatumShape D hsum)
  unfold cuspidalDatumPacket parabolicRationalPeriodization
  rw [← χ.tsum_eq]
  refine tsum_congr fun c => ?_
  dsimp only
  have hχc : χ c = Quotient.mk _ (rationalSubgroupEquiv F N (Quotient.out c)) := by
    conv_lhs => rw [← Quotient.out_eq c]
    rfl
  have hrel : Quotient.out (χ c) * (rationalSubgroupEquiv F N (Quotient.out c))⁻¹ ∈
      (cuspidalDatumShape D hsum).parabolic F := by
    have h2 := Quotient.exact ((Quotient.out_eq (χ c)).trans hχc).symm
    exact (QuotientGroup.rightRel_apply).mp h2
  have hout : AdelicGL.rational F N (Quotient.out (χ c)) * e g =
      AdelicGL.rational F N (Quotient.out (χ c) * (rationalSubgroupEquiv F N (Quotient.out c))⁻¹) *
        e ((Quotient.out c : rationalSubgroup F G).val * g) := by
    have hm : e ((Quotient.out c : rationalSubgroup F G).val * g) =
        AdelicGL.rational F N (rationalSubgroupEquiv F N (Quotient.out c)) * e g := by
      rw [map_mul, adelicEquiv_rationalSubgroupEquiv]
      rfl
    rw [hm, ← mul_assoc, ← map_mul, inv_mul_cancel_right]
  rw [hout, cuspidalDatumCentreProjection_height_rational_mul F D hsum ⟨_, hrel⟩,
    hφ _ hrel, mul_comm]

variable [CompactSpace (AdeleQuotient F)]

set_option maxHeartbeats 4200000 in
/-- Every pseudo-Eisenstein packet of a split-trivial two-block datum is the
periodization of a smooth compact one-dimensional profile. -/
theorem exists_blockSwapProfile_of_datumSection
    {S : ∀ j, CuspidalOperatorRealization F ((D) j)} (hS : ∀ i, IsTrivialOnSplitCentre (S i))
    {φ : AdelicGL F N → ℂ} (hφ : IsCuspidalDatumSection D hsum S φ)
    {h : (Fin 2 → ℝ) → ℂ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hs : HasCompactSupport h) :
    ∃ f : smoothHeightProfiles, ∀ g : A, cuspidalDatumPacket D hsum φ h (e g) =
      blockSwapProfilePeriodization F r t (blockSwapSchemeSection F r t φ) f g := by
  let f : smoothHeightProfiles := ⟨cuspidalDatumMellinProfile blockSwapHeightEmbedding h,
    cuspidalDatumMellinProfile_contDiff_hasCompactSupport blockSwapHeightEmbedding_injective hh hs⟩
  refine ⟨f, fun g => ?_⟩
  rw [datumPacket_eq_periodization F r t (IsCuspidalDatumSection.rational_parabolic_mul D hsum (by omega) hS hφ),
    blockSwapProfilePeriodization]
  refine congrArg (fun w : A → ℂ => parabolicRationalPeriodization ((fam).p I) w g) ?_
  funext x
  rw [blockSwapCentreProjection_height F r t x]
  rfl

/-- The two equal-rank continuation conditions for all sections of an ordered pair. -/
def HasBlockSwapDatumContinuation (T : CuspidalOperatorRealization F r)
    (T' : CuspidalOperatorRealization F t) : Prop :=
  r = t → ∀ φ : AdelicGL F N → ℂ, IsSection T T' φ →
    (∃ s : ℝ, HasBlockSwapIntertwiningLinePoleProfile F r t φ s (IsBlockSwapSelfPair T T')) ∧
    ∀ g : A, HasRightQuotientContinuation (fun z => blockSwapStandardIntegral F r t
      (blockSwapSchemeSection F r t φ) (z • lineParameter F r t) g)

local notation "dG" => normOneRationalQuotientHaarMeasure F G
local notation "Q₁" => NormOneRationalQuotient F G

set_option maxHeartbeats 4500000 in
/-- The norm-one pullback sends the canonical two-block datum packet space into
the closed span of the one-dimensional periods. -/
theorem map_cuspidalDatumPacketSpace_le_blockSwapPacketSpan
    (S : ∀ j, CuspidalOperatorRealization F ((D) j)) (hS : ∀ i, IsTrivialOnSplitCentre (S i))
    (hc : HasBlockSwapDatumContinuation F r t (S 0) (dualRealization (S 1))) :
    (cuspidalDatumPacketSpace F M D hsum S).map (canonicalNormOnePullback hGL).toLinearMap ≤
      blockSwapPacketSpan F r t (S 0) (dualRealization (S 1)) := by
  apply Submodule.map_le_iff_le_comap.mpr
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    ((Submodule.isClosed_topologicalClosure _).preimage (canonicalNormOnePullback hGL).continuous)
  rintro y ⟨φ, h, v, hφ, hh, hs, hv, hy⟩
  have hsec : IsSection (S 0) (dualRealization (S 1)) φ := by
    rw [isSection_iff_blockSwapDatum F r t, blockSwapDatum_dualRealization F r t S]
    exact hφ
  obtain ⟨f, hf⟩ := exists_blockSwapProfile_of_datumSection F r t hS hφ hh hs
  change canonicalNormOnePullback hGL y ∈ blockSwapPacketSpan F r t (S 0) (dualRealization (S 1))
  apply Submodule.le_topologicalClosure
  refine Submodule.subset_span ⟨φ, f, hsec, isCuspidalAlong_blockSwapSchemeSection F r t hsec,
    fun he => (hc he φ hsec).1, fun he => (hc he φ hsec).2, ?_⟩
  refine (canonicalNormOnePullback_ae hGL y).trans ?_
  rw [coe_canonicalNormOneQuotientHomeomorph]
  refine (normOneToQuotient_ae_eq_of_isCanonicalGeneralLinearFormClass hy).trans ?_
  exact Filter.Eventually.of_forall fun q => (hv _).trans (hf q.out.val)

end Langlands.Global.GeneralLinearResidual
