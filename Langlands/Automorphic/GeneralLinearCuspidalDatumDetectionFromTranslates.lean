import Langlands.Automorphic.ArchimedeanFixedCompactDensity
import Langlands.Automorphic.GeneralLinearBlockPeriodCuspidalAlong
import Langlands.Automorphic.GeneralLinearCuspidalDatumPacketUnfoldingProof
import Langlands.Automorphic.GeneralLinearCuspidalDatumSmoothPairingDetection
import Langlands.Automorphic.GroupSchemeCuspidalConvolutionCompact
import Langlands.Automorphic.GroupSchemeParabolicBiFiniteRecovery

/-! # Block constant terms detected by translated packet pairings -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 4200000

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints GeneralLinearGroupPoints
  GeneralLinearStandardFamily PositiveRealTorus RestrictionSplitCentre RepresentationGrowth
  CuspidalFixedSmoothDensity Langlands.CompactRepresentativeWeights LeftCosetSpace

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)
  {k : ℕ} (d : Fin (k + 1) → ℕ) (hd : ∑ i, (d i + 1) = r + 1)

local notation "n" => r + 1
local notation "G" => groupScheme (Fin n) (CommRingCat.of F)
local notation "hG" => isConnectedReductive_generalLinear F (Fin n)
local notation "rho" => MatrixRepresentation.standard (Fin n) (CommRingCat.of F)
local notation "A" => AdelicGroupPoints F G
local notation "A₁" => normOneSubgroup F G
local notation "T" => canonicalTorus F G
local notation "i" => canonicalComponent F G
local notation "Q" => PositiveRationalQuotient F G T i
local notation "μQ" => positiveRationalQuotientHaarMeasure F G T i
local notation "V" => Lp ℂ 2 (canonicalMeasure F G)
local notation "E" => canonicalL2Equiv F G
local notation "act" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "B" => cuspidalDatumShape d hd
local notation "fam" => family F n
local notation "J" => blockIndex F n (cuspidalDatumShape d hd)
local notation "p" => (fam).p J
local notation "Λ" => parabolicRationalNormOneSubgroup p
local notation "K∞" => generalLinearStandardInfiniteCompact F n
local notation "period[" P "]" => properParabolicPositivePeriod F G parabolicDynamic hG T i P

private local instance (s : ℕ) : IsAffine (groupScheme (Fin s) (CommRingCat.of F)).X.left :=
  isAffine_groupScheme (Fin s) _

private local instance (s : ℕ) : LocallyOfFiniteType (groupScheme (Fin s) (CommRingCat.of F)).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin s)).smooth
  inferInstance

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

omit [CompactSpace (AdeleQuotient F)] in
private theorem parabolicFundamentalDomain_eq (P : ProperRationalParabolic G)
    (hP : P.val.val = blockParabolic (Fin n) (CommRingCat.of F) (standardBlockWeight (B).cuts)) :
    fundamentalDomain Λ (isDiscrete_parabolicRationalNormOneSubgroup p) =
      fundamentalDomain (generalLinearParabolicRationalNormOne F r P)
        (isDiscrete_generalLinearParabolicRationalNormOne F r P) := by
  have hRange : SubgroupFunctor.range p = P.val.val := by
    rw [show SubgroupFunctor.range p = blockShapeParabolic B (CommRingCat.of F)
      from range_p_blockIndex F n B, hP, standardBlockWeight_eq_blockShapeWeight,
      blockParabolic_blockShapeWeight]
  have hGrp : Λ = generalLinearParabolicRationalNormOne F r P := by
    ext x
    change (x ∈ Λ) ↔ x ∈ rationalNormOneSubgroup F G ∧ x.val ∈ AdelicSubgroupPoints.adelicPoints F G P.val.val
    rw [← hRange]
    constructor
    · intro hx
      obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hx
      exact ⟨⟨_, (mapNormOne_rationalNormOne F _ G p a).symm⟩,
        rationalImage_le_adelicPoints p ⟨a, rfl⟩⟩
    · rintro ⟨⟨b, hb⟩, hx⟩
      have hb' : (rational F G b) = x.val := congrArg Subtype.val hb
      have hx' : rational F G b ∈ AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range p) :=
        hb' ▸ hx
      obtain ⟨a, ha⟩ :=
        (rational_mem_adelicPoints_range_iff ((fam).isCompatible J).parabolic.isClosedSubgroup b).mp hx'
      exact ⟨rationalNormOne F _ a, ⟨a, rfl⟩, Subtype.ext
        ((map_rational p a).trans ((congrArg (rational F G) ha).trans hb'))⟩
  let fd (s : {s : Subgroup A₁ // IsDiscrete (s : Set A₁)}) := fundamentalDomain s.val s.property
  exact congrArg fd (Subtype.ext hGrp :
    (⟨Λ, isDiscrete_parabolicRationalNormOneSubgroup p⟩ : {s : Subgroup A₁ // IsDiscrete (s : Set A₁)}) =
      ⟨_, isDiscrete_generalLinearParabolicRationalNormOne F r P⟩)

omit [CompactSpace (AdeleQuotient F)] in
private theorem dense_standardInfinitePointWeights [CompactSpace K∞] :
    Dense (finiteWeights (K := K∞) : Set C(K∞, ℂ)) := by
  let : Fintype (ArchimedeanComplexIndex F n) := Fintype.ofFinite _
  let j : K∞ →* standardInfiniteCompact F n :=
    { toFun := fun x => ⟨infiniteHomeomorph F n x.val, x.property⟩
      map_one' := Subtype.ext (map_one (infiniteHomeomorph F n))
      map_mul' := fun x y => Subtype.ext (map_mul (infiniteHomeomorph F n) x.val y.val) }
  have hj : Continuous j :=
    ((infiniteHomeomorph F n).continuous.comp continuous_subtype_val).subtype_mk _
  have hji : Function.Injective j := fun _ _ h =>
    Subtype.ext ((infiniteHomeomorph F n).injective (congrArg Subtype.val h))
  exact dense_finiteWeights ((compactComplexRepresentation F n).comp j)
    (fun v => (continuous_compactComplexRepresentation_orbit v).comp hj)
    (compactComplexRepresentation_injective.comp hji)

/-- Orthogonality to every datum packet space after each right translation,
together with vanishing of the strict refinement periods, detects the block period. -/
def GeneralLinearCuspidalDatumDetectionFromTranslatesStatement : Prop :=
  ∀ y : V, (∀ C : GeneralLinear.BlockShape n, (B).cuts ⊂ C.cuts →
      HasVanishingStandardBlockL2ConstantTerm F r y C) →
    (∀ a : A, ∀ S : ∀ b, CuspidalOperatorRealization F (d b),
      (∀ b, CuspidalPairPoles.IsTrivialOnSplitCentre (S b)) →
      act a y ∈ (cuspidalDatumPacketSpace F r d hd S)ᗮ) →
    ∀ P : ProperRationalParabolic G,
      P.val.val = blockParabolic (Fin n) (CommRingCat.of F) (standardBlockWeight (B).cuts) →
      period[P] ((E).symm y) =ᵐ[(Measure.haar : Measure A₁)] 0

theorem generalLinearCuspidalDatumDetectionFromTranslates :
    GeneralLinearCuspidalDatumDetectionFromTranslatesStatement F r d hd := by
  classical
  intro y hRef hTrans P hP
  let split := isSplitComponent_canonicalComponent F G
  let hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let := canonical_finiteIndex F G hG
  obtain ⟨I, hI, ⟨e⟩⟩ := split.isCentralSplitTorus.isSplitSubtorus.1
  let := Fintype.ofFinite I
  let hc := split.1.2
  let hs := (hG).smoothDimension_spec
  let μA := (Measure.haar : Measure A)
  let := positiveRationalQuotient_borelSpace F G T i hi I e hc
  let : (Measure.haar : Measure A₁).IsMulRightInvariant :=
    adelicHaarUnimodularity.1 F G (hG).smooth (hG).connectedSpace
  let eL := E
  let v := eL.symm y
  let π := haarQuotientL2BoundedRightAction F G T i hi I e hc
  let : CompactSpace K∞ := isCompact_iff_compactSpace.mp
    (generalLinearStandardInfiniteCompact_isMaximalCompact F n).1
  apply groupSchemeParabolicBiFiniteRecovery F G parabolicDynamic hG T i hi I e hc P hs K∞
    (dense_standardInfinitePointWeights F r) v
  intro h hh _ _
  have hInt : Integrable h μA := hh.1.1.integrable_of_hasCompactSupport hh.2.1
  let w := haarQuotientL2IntegratedAction F G T i hi I e hc μA h hInt v
  let y' := eL w
  have hw : eL.symm y' = w := eL.symm_apply_apply w
  have hRef' (C : GeneralLinear.BlockShape n) (hC : (B).cuts ⊂ C.cuts) :
      HasVanishingStandardBlockL2ConstantTerm F r y' C := by
    intro P' hP'
    change period[P'] (eL.symm y') =ᵐ[(Measure.haar : Measure A₁)] 0
    rw [hw]
    exact properParabolicPositivePeriod_integratedAction_ae_zero F G parabolicDynamic hG T i
      hi I e hc P' μA h hInt v (hRef C hC P' hP')
  have hrho : IsClosedSubgroup rho := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  obtain ⟨m, hm⟩ := positiveQuotientLpSmoothing_globalGrowth T i hi I e hc hG hs rho
    (Nat.succ_pos r) hrho
  let g := positiveQuotientLpSmoothing T i h v
  have hg : IsAdelicSmoothFunction F G g := (hm h hh).1 v
  let c : C(Q, ℂ) := ⟨lift (positiveRationalSubgroup F G T i) g
    (positiveQuotientLpSmoothing_invariant T i h v),
    continuous_lift _ _ _ hg.1⟩
  have hwc : (w : Q → ℂ) =ᵐ[μQ] c := positiveQuotientLpSmoothing_ae_eq T i hi I e hc h hInt v
  let f := positiveQuotientContinuousPullback F G T i c
  have hCusp := generalLinearBlockPeriodCuspidalAlong F r y' B c (hw ▸ hwc) hRef'
  have hGrowth (s : List (InfiniteAdelicGroupPoints.smoothModel F (hG).smoothDimension)) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : A, ‖adelicIteratedDirectionalValue hs s (evaluate F G f) x‖ ≤
        C * adelicHeight F G rho x ^ (m : ℝ) := by
    obtain ⟨C, hC, hBnd⟩ := (hm h hh).2 s
    refine ⟨C * ‖v‖, mul_nonneg hC (norm_nonneg _), fun x => ?_⟩
    rw [Real.rpow_natCast, mul_right_comm]
    exact hBnd v x
  have hPeriod : period[P] w =ᵐ[(Measure.haar : Measure A₁)]
      fun x => (fam).constantTerm J (evaluate F G f) x.val := by
    have hEq := properParabolicPositivePeriod_congr_ae F G parabolicDynamic hG T i hi I e hc P
      w c (Lp.stronglyMeasurable w) c.continuous.stronglyMeasurable hwc
    filter_upwards [hEq] with x hx
    exact hx.2.trans ((properParabolicPositivePeriod_eq_constantTerm F G parabolicDynamic hG T i P c x).trans
      (standardConstantTerm_eq_canonical_block F r B P hP f x.val).symm)
  refine hPeriod.trans (generalLinearCuspidalDatumSmoothPairingDetection F d hd
    (Nat.succ_pos r) f hg hCusp (m : ℝ) (Nat.cast_nonneg _) hGrowth ?_)
  intro S hS φ h₀ hφ hh₀ hCompact
  obtain ⟨fv, u, b, hb, hPacket, hu, hUnfold⟩ :=
    generalLinearCuspidalDatumPacketUnfolding F r (k + 1) d hd S hS φ h₀ hφ hh₀ hCompact
  have hMem : u ∈ cuspidalDatumPacketSpace F r d hd S :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, h₀, fv, hφ, hh₀, hCompact, hPacket, hu⟩)
  have hOrth (a : A) : inner ℂ (eL.symm u) (π a v) = 0 := by
    rw [← eL.inner_map_map]
    have he : eL (π a v) = act a y := by
      change E (quotientL2RightAction F G T i μQ
        (haarQuotientMeasureRightInvariant F G T i hi I e hc) a v) = act a y
      rw [canonicalL2Equiv_rightAction]
      exact congrArg (act a) (eL.apply_symm_apply y)
    rw [eL.apply_symm_apply, he]
    exact Submodule.inner_right_of_mem_orthogonal hMem (hTrans a S hS)
  have hZero : inner ℂ u y' = 0 := by
    rw [← eL.apply_symm_apply u, show y' = eL w from rfl, eL.inner_map_map]
    change innerSL ℂ (eL.symm u) w = 0
    rw [show w = ∫ a, h a • π a v ∂μA from haarQuotientL2IntegratedAction_apply F G T i
      hi I e hc μA h hInt v]
    have hI : Integrable (fun a : A => h a • π a v) μA :=
      haarQuotientL2ActionIntegrand_integrable F G T i hi I e hc μA h hInt v
    rw [← (innerSL ℂ (eL.symm u)).integral_comp_comm hI]
    simp only [map_smul, innerSL_apply_apply, hOrth, smul_zero, integral_zero]
  obtain ⟨hUnfoldInt, hUnfoldEq⟩ := hUnfold P hP y'
  have hIntegral : (∫ x in fundamentalDomain (generalLinearParabolicRationalNormOne F r P)
      (isDiscrete_generalLinearParabolicRationalNormOne F r P),
        cuspidalDatumUnfoldedIntegrand d hd P y' φ h₀ x ∂(Measure.haar : Measure A₁)) = 0 := by
    have := hZero.symm.trans hUnfoldEq
    exact (mul_eq_zero.mp this.symm).resolve_left (by exact_mod_cast hb.ne')
  rw [parabolicFundamentalDomain_eq F r d hd P hP]
  have hTestsEq : (fun x : A₁ => starRingEnd ℂ (cuspidalDatumProfileSection d hd φ h₀ x.val) *
      (fam).constantTerm J (evaluate F G f) x.val) =ᵐ[(Measure.haar : Measure A₁)]
        cuspidalDatumUnfoldedIntegrand d hd P y' φ h₀ := by
    filter_upwards [hPeriod] with x hx
    unfold cuspidalDatumUnfoldedIntegrand
    rw [hw, hx]
    rfl
  let D := fundamentalDomain (generalLinearParabolicRationalNormOne F r P)
    (isDiscrete_generalLinearParabolicRationalNormOne F r P)
  have hTestsEq' : _ =ᵐ[(Measure.haar : Measure A₁).restrict D]
      cuspidalDatumUnfoldedIntegrand d hd P y' φ h₀ := ae_restrict_of_ae hTestsEq
  exact ⟨hUnfoldInt.congr hTestsEq'.symm, (integral_congr_ae hTestsEq').trans hIntegral⟩

end Langlands.Automorphic.DiscreteHeckeIsolation
