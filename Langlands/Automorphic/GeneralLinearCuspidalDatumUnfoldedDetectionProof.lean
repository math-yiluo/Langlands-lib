import Langlands.Automorphic.GeneralLinearCuspidalDatumAveragedPacketL2Bound
import Langlands.Automorphic.GeneralLinearCanonicalAveragedTranslateClass
import Langlands.Automorphic.GeneralLinearCuspidalDatumPacketUnfoldingProof
import Langlands.Analysis.ProfilePartitionApproximation

/-! # Detection of the block constant term of `L²([GL_n])` by unfolded cuspidal pairings

The closed span of the packet classes of a cuspidal shape is stable under the compact averages
of right translates, hence under right translation, and the unfolded pairing hypothesis then
detects the block period. -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped ENNReal CategoryTheory.MonObj Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
  AdelicGroupPoints GeneralLinearGroupPoints PositiveRealTorus RestrictionSplitCentre
  Langlands.Automorphic.GroupSchemeFunctions Langlands.CompactRepresentativeWeights

attribute [local instance] blockCompactMeasurableSpace blockCompactBorelSpace
  blockCompactSecondCountable

private local instance detectionGLAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  isAffine_groupScheme (Fin n) _

private local instance detectionGLFiniteType (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin n)).smooth
  inferInstance

variable (F : Type) [Field F] [NumberField F] (r : ℕ)

local notation "G" => groupScheme (Fin (r + 1)) (CommRingCat.of F)
local notation "V" => Lp ℂ 2 (canonicalMeasure F G)
local notation "A" => AdelicGroupPoints F G
local notation "hG" => isConnectedReductive_generalLinear F (Fin (r + 1))
local notation "act" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "K∞" => standardInfiniteCompact F (r + 1)
local notation "μK" => Langlands.Analysis.compactProbabilityHaar K∞
local notation "mA" => adelicHomeomorph F (r + 1)

set_option maxHeartbeats 600000 in
/-- A central adelic point in the canonical rational subgroup acts trivially on canonical
`L²([GL_n])`. -/
theorem canonicalL2RightAction_of_central (z : A) (hzc : ∀ x : A, z * x = x * z)
    (hz : z ∈ canonicalRationalSubgroup F G) (v : V) : act z v = v := by
  let Γ := canonicalRationalSubgroup F G
  have htranslate (q : LeftCosetSpace Γ) : LeftCosetSpace.rightTranslate Γ z q = q := by
    obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective Γ q
    rw [LeftCosetSpace.rightTranslate_mk, ← hzc x]
    exact LeftCosetSpace.mk_subgroup_mul Γ ⟨z, hz⟩ x
  apply Lp.ext
  refine (coeFn_rationalQuotientL2RightTranslate F G _
    (canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG) z v).trans ?_
  exact Filter.Eventually.of_forall fun q => congrArg (v : LeftCosetSpace Γ → ℂ) (htranslate q)

set_option synthInstance.maxHeartbeats 400000 in
/-- Every adelic point acts on canonical `L²([GL_n])` as a point of norm one: its positive
central factor acts trivially. -/
theorem exists_normOne_canonicalL2RightAction_eq (a : A) :
    ∃ a₁ ∈ normOneSubgroup F G, ∀ v : V, act a v = act a₁ v := by
  let T := canonicalTorus F G
  let i := canonicalComponent F G
  let split := isSplitComponent_canonicalComponent F G
  let hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let := canonical_finiteIndex F G hG
  obtain ⟨I, hI, ⟨e⟩⟩ := split.isCentralSplitTorus.isSplitSubtorus.1
  let := Fintype.ofFinite I
  let hc := split.1.2
  let p := positiveFactor F G T i hi I e a
  let z := positivePointMap F G T i p
  let a₁ := normOneFactor F G T i hi I e a
  have hza : z * a₁.val = a := positivePointMap_mul_normOneFactor F G T i hi I e a
  have hzc : ∀ x : A, z * x = x * z := fun x => (positivePointMap_commute F G T i hc p x).eq
  have hz : z ∈ canonicalRationalSubgroup F G := by
    change z ∈ canonicalSubgroup F G ⊔ _
    apply Subgroup.mem_sup_left
    rw [canonicalSubgroup_eq_imageSubgroup]
    exact ⟨p.val, p.property, rfl⟩
  refine ⟨a₁.val, a₁.property, fun v => ?_⟩
  rw [← hza, map_mul]
  exact canonicalL2RightAction_of_central F r z hzc hz _

variable [CompactSpace (AdeleQuotient F)] {k : ℕ} (d : Fin (k + 1) → ℕ)
  (hd : ∑ j, (d j + 1) = r + 1)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Averaged translates at norm-one points.** For an adelic point `a` of norm one, a packet
class `u` of the shape and a weight `w` with finite-dimensional left translation orbit, the
compact average `∫ w(κ) act(κ) act(a) u dκ` lies in the closed span of the packet classes. -/
theorem averagedTranslate_mem_shapePacketSpan_of_normOne (a : A) (ha : a ∈ normOneSubgroup F G)
    (u : V) (hu : u ∈ cuspidalDatumShapePacketClasses F r d hd)
    (w : C(K∞, ℂ)) (hw : w ∈ (finiteWeights : StarSubalgebra ℂ C(K∞, ℂ))) :
    (∫ κ, w κ • act (compactParameter F r κ) (act a u) ∂μK) ∈
      cuspidalDatumShapePacketSpan F r d hd := by
  classical
  obtain ⟨S, hS, φ, h₀, f, hφ, hh₀, hs₀, hfφ, hfu⟩ := hu
  obtain ⟨f', hX, hf'⟩ := canonicalAveragedTranslateClass F r u f hfu w a
  have ha' : (mA).symm (mA a) ∈ normOneSubgroup F G := by
    rw [ContinuousMulEquiv.symm_apply_apply]
    exact ha
  have hf'' : ∀ g, ContinuousRationalFunctions.evaluate F (r + 1) f' g =
      ∫ κ, w κ * cuspidalDatumPacket d hd φ h₀
        (g * AdelicGL.ofInfinite F (r + 1) κ.val * mA a) ∂μK := by
    intro g
    rw [hf' g]
    simp only [hfφ]
  obtain ⟨C, hC0, hC⟩ := exists_bound_cuspidalDatumHeightShift F d hd (mA a)
  have hK₀ : IsCompact (tsupport h₀ + Metric.closedBall (0 : Fin (k + 1) → ℝ) (C + 1)) :=
    hs₀.isCompact.add (isCompact_closedBall 0 (C + 1))
  obtain ⟨h₁, hh₁, hs₁, hh₁E⟩ := exists_smooth_hasCompactSupport_one_le
    (hK₀.add (isCompact_closedBall (0 : Fin (k + 1) → ℝ) C))
  have hh₁K : ∀ x ∈ tsupport h₀ + Metric.closedBall (0 : Fin (k + 1) → ℝ) (C + 1),
      ∀ c : Fin (k + 1) → ℝ, ‖c‖ ≤ C → 1 ≤ ‖h₁ (x + c)‖ := fun x hx c hc =>
    hh₁E _ (Set.add_mem_add hx (mem_closedBall_zero_iff.mpr hc))
  have hB : ∫⁻ q : NormOneRationalQuotient F G,
      cuspidalDatumAbsolutePacket d hd φ h₁ (mA q.out.val) ^ 2
        ∂normOneRationalQuotientHaarMeasure F G < ⊤ :=
    lintegral_cuspidalDatumAbsolutePacket_sq_lt_top d hd (Nat.succ_pos r) hS hφ hh₁ hs₁
  have hKc : ‖w‖ₑ ^ 2 * ∫⁻ q : NormOneRationalQuotient F G,
      cuspidalDatumAbsolutePacket d hd φ h₁ (mA q.out.val) ^ 2
        ∂normOneRationalQuotientHaarMeasure F G ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top enorm_ne_top) hB.ne
  change _ ∈ (Submodule.span ℂ (cuspidalDatumShapePacketClasses F r d hd)).topologicalClosure
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, EMetric.mem_closure_iff]
  intro δ hδ
  obtain ⟨n₀, hn₀, hlt⟩ := ENNReal.exists_nnreal_pos_mul_lt hKc (pow_ne_zero 2 hδ.ne')
  have hε : 0 < Real.sqrt n₀ := Real.sqrt_pos.mpr (by exact_mod_cast hn₀)
  have hεsq : ENNReal.ofReal (Real.sqrt n₀) ^ 2 = (n₀ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_pow hε.le, Real.sq_sqrt n₀.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  obtain ⟨s, χ, hχd, hχs, happrox⟩ := Langlands.Analysis.profilePartitionApproximation (k + 1)
    h₀ hh₀ hs₀ C (Real.sqrt n₀) hC0 hε
  have hΘ : ∀ y : Fin (k + 1) → ℝ, IsCuspidalDatumSection d hd S
      (compactAveragedSection F (heightProfileWeight d hd w (fun z => h₀ (y + z)) (mA a)) φ
        (mA a)) := fun y =>
    compactAveragedHeightSection F d hd S hS φ hφ w hw (fun z => h₀ (y + z))
      (hh₀.comp (contDiff_const.add contDiff_id)) (mA a)
  have hχc : ∀ y ∈ s, ContDiff ℝ (⊤ : ℕ∞) (fun x => (χ y x : ℂ)) := fun y hy =>
    Complex.ofRealCLM.contDiff.comp (hχd y hy)
  have hχcs : ∀ y ∈ s, HasCompactSupport (fun x => (χ y x : ℂ)) := fun y hy =>
    (hχs y hy).comp_left Complex.ofReal_zero
  have hex : ∀ y ∈ s, ∃ (fy : ContinuousRationalFunctions F (r + 1)) (vy : V),
      (∀ g, ContinuousRationalFunctions.evaluate F (r + 1) fy g =
        cuspidalDatumPacket d hd
          (compactAveragedSection F (heightProfileWeight d hd w (fun z => h₀ (y + z)) (mA a)) φ
            (mA a)) (fun x => (χ y x : ℂ)) g) ∧
      IsCanonicalGeneralLinearFormClass F r vy fy := by
    intro y hy
    obtain ⟨fy, vy, -, -, hev, hcan, -⟩ := generalLinearCuspidalDatumPacketUnfolding F r (k + 1)
      d hd S hS _ _ (hΘ y) (hχc y hy) (hχcs y hy)
    exact ⟨fy, vy, hev, hcan⟩
  choose! fy vy hfy hvy using hex
  refine ⟨∑ y ∈ s, vy y, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun y hy => Submodule.subset_span
      ⟨S, hS, _, _, fy y, hΘ y, hχc y hy, hχcs y hy, hfy y hy, hvy y hy⟩
  · rw [edist_eq_enorm_sub]
    have hbound := enorm_sq_averagedPacket_sub_le d hd hS hφ hh₀.continuous hs₀ w ha' hC s χ hχs
      _ happrox hh₁.continuous hh₁K hX hf'' vy fy hvy hfy
    rw [hεsq] at hbound
    have h2 := lt_of_le_of_lt hbound hlt
    refine lt_of_not_ge fun hcon => ?_
    have h3 : δ ^ 2 ≤ ‖(∫ κ, w κ • act (compactParameter F r κ) (act a u) ∂μK) -
        ∑ y ∈ s, vy y‖ₑ ^ 2 := by gcongr
    exact lt_irrefl _ (lt_of_le_of_lt h3 h2)

/-- **Averaged packet translation.** Compact averages of right translates of packet classes
against weights with finite-dimensional left translation orbits lie in the closed span of the
packet classes of the shape. -/
theorem generalLinearCuspidalDatumAveragedPacketTranslation :
    GeneralLinearCuspidalDatumAveragedPacketTranslationStatement F r d hd := by
  intro a u hu w hw
  obtain ⟨a₁, ha₁, hact⟩ := exists_normOne_canonicalL2RightAction_eq F r a
  rw [hact u]
  exact averagedTranslate_mem_shapePacketSpan_of_normOne F r d hd a₁ ha₁ u hu w hw

/-- **Detection of the block constant term by unfolded cuspidal pairings.** -/
theorem generalLinearCuspidalDatumUnfoldedDetection :
    GeneralLinearCuspidalDatumUnfoldedDetectionStatement :=
  generalLinearCuspidalDatumUnfoldedDetection_of_packetTranslation fun F _ _ _ r _ d hd =>
    generalLinearCuspidalDatumPacketTranslation_of_averaged F r d hd
      (generalLinearCuspidalDatumAveragedPacketTranslation F r d hd)

end Langlands.Automorphic.DiscreteHeckeIsolation
