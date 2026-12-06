import Langlands.Automorphic.CuspidalJointAdmissibility
import Langlands.Automorphic.GeneralLinearCanonicalCuspidalFormClassProof
import Langlands.Automorphic.GeneralLinearQuotientJointRecovery
import Langlands.Automorphic.GeneralLinearSummandCompactFinite
import Langlands.Global.AdelicHaarUnimodularityProof

/-! # Compact averages of translated cuspidal coefficients -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 12000000

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis Langlands.Analysis.NormalizedAverage
  Langlands.Archimedean Langlands.CompactRepresentativeWeights Langlands.FiniteVectors
  AdelicGroupPoints GeneralLinearGroupPoints PositiveRealTorus RestrictionSplitCentre

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)
  (S : CuspidalOperatorRealization F r)

local notation "n" => r + 1
local notation "G" => groupScheme (Fin n) (CommRingCat.of F)
local notation "hG" => isConnectedReductive_generalLinear F (Fin n)
local notation "T" => canonicalTorus F G
local notation "i" => canonicalComponent F G
local notation "Q" => PositiveRationalQuotient F G T i
local notation "μQ" => positiveRationalQuotientHaarMeasure F G T i
local notation "A" => AdelicGroupPoints F G
local notation "K∞" => standardInfiniteCompact F n
local notation "μK" => compactProbabilityHaar K∞
local notation "R" => S.realization
local notation "m" => adelicHomeomorph F n
local notation "value" => (fun v : S.Space => ContinuousRationalFunctions.evaluate F n ((R).toContinuous v) ∘ m)

private local instance (s : ℕ) : IsAffine (groupScheme (Fin s) (CommRingCat.of F)).X.left :=
  isAffine_groupScheme (Fin s) _

private local instance (s : ℕ) : LocallyOfFiniteType (groupScheme (Fin s) (CommRingCat.of F)).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin s)).smooth
  inferInstance

private local instance (s : ℕ) : AddCommGroup (RationalInvariantFunctions F s) := Submodule.addCommGroup _
private local instance (s : ℕ) : AddCommGroup (ContinuousRationalFunctions F s) := Submodule.addCommGroup _
private local instance (s : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F s) := Submodule.addCommGroup _
private local instance (s : ℕ) : AddCommGroup (AutomorphicForms F s) := Submodule.addCommGroup _
private local instance (s : ℕ) : AddCommGroup (StableAutomorphicFunctions F s) := Submodule.addCommGroup _
private local instance : AddCommGroup S.Space := Submodule.addCommGroup (R).toSubmodule
private local instance : MeasurableSpace K∞ := borel _
private local instance : BorelSpace K∞ := ⟨rfl⟩

/-- Averaging an archimedean translate of a realized cuspidal coefficient over
the standard compact against a representative weight gives a coefficient of
the same realization. -/
def GeneralLinearCuspidalCoefficientCompactTranslateStatement : Prop :=
  CuspidalPairPoles.IsTrivialOnSplitCentre S →
    ∀ (v : S.Space) (a : InfiniteAdelicGL F n) (w : C(K∞, ℂ)), w ∈ finiteWeights →
    ∃ v' : S.Space, ∀ g : A,
      value v' g = ∫ k, w k * value v (g * (compactParameter F r k * archimedeanAdelicHom F r a)) ∂μK

theorem generalLinearCuspidalCoefficientCompactTranslate :
    GeneralLinearCuspidalCoefficientCompactTranslateStatement F r S := by
  classical
  intro hS v a w hw
  let split := isSplitComponent_canonicalComponent F G
  let hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let := canonical_finiteIndex F G hG
  obtain ⟨I, hI, ⟨e⟩⟩ := split.isCentralSplitTorus.isSplitSubtorus.1
  let := Fintype.ofFinite I
  let hc := split.1.2
  let : (Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant :=
    adelicHaarUnimodularity.1 F G (hG).smooth (hG).connectedSpace
  let := positiveRationalQuotient_borelSpace F G T i hi I e hc
  let hdesc := hasPositiveDescent_of_isTrivialOnSplitCentre F r S hS
  let Φ := RealizationSummand.classMap F r T i S hdesc hi I e hc parabolicDynamic
  let j := (fullAEL2CuspidalSubmodule F G parabolicDynamic hG T i hi I e hc).subtype.comp Φ
  have hj (z : S.Space) : IsGeneralLinearFormClass F r T i (j z) ((R).toContinuous z) :=
    RealizationSummand.isGeneralLinearFormClass_classMap F r T i S hdesc hi I e hc parabolicDynamic z
  have hji : Function.Injective j :=
    Subtype.val_injective.comp (RealizationSummand.classMap_injective F r T i S hdesc hi I e hc parabolicDynamic)
  let ρ := haarQuotientL2BoundedRightAction F G T i hi I e hc
  let D := (LinearMap.range j).topologicalClosure
  have hInv (x : A) (z : D) : ρ x z.val ∈ D :=
    generalLinearQuotientFormClassClosure F r T i hi I e hc R j hj x z.val z.property
  let π := invariantSubmoduleRepresentation ρ D hInv
  let jf := (m).symm.toMulEquiv.toMonoidHom.comp (AdelicGL.ofFinite F n).toMonoidHom
  let jk := (archimedeanAdelicHom F r).comp (standardInfiniteCompact F n).subtype
  let σ : Representation ℂ (FiniteAdelicGL F n) D :=
    ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp (π.comp jf)
  let τ : Representation ℂ K∞ D :=
    ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp (π.comp jk)
  let J := rangeClosureEmbedding j
  have hJf (x : FiniteAdelicGL F n) (z : S.Space) :
      J ((R).finiteRepresentation x z) = σ x (J z) :=
    Subtype.ext (generalLinear_formClass_finiteRepresentation F r T i hi I e hc R j hj x z)
  have hJk (k : K∞) (z : S.Space) :
      J ((R).compactRepresentation k z) = τ k (J z) :=
    Subtype.ext (generalLinear_formClass_compactRepresentation F r T i hi I e hc R j hj k z)
  have hInner (x : A) (u v : D) : inner ℂ (π x u) (π x v) = inner ℂ u v :=
    (rightIsometry F r T i hi I e hc x).inner_map_map u.val v.val
  let JM : (R).finiteRepresentation.IntertwiningMap σ := ⟨J, fun x => LinearMap.ext (hJf x)⟩
  let bD : InvariantPositiveForm σ := ⟨InnerProductSpace.toCore, fun x => hInner (jf x)⟩
  let b := bD.comap JM (rangeClosureEmbedding_injective j hji)
  have hb (k : K∞) (u v : S.Space) :
      b.inner ((R).compactRepresentation k u) ((R).compactRepresentation k v) = b.inner u v := by
    change inner ℂ (J ((R).compactRepresentation k u)) (J ((R).compactRepresentation k v)) =
      inner ℂ (J u) (J v)
    exact (congrArg₂ (inner ℂ) (hJk k u) (hJk k v)).trans (hInner (jk k) (J u) (J v))
  let t := archimedeanAdelicHom F r a
  let u := ρ t (j v)
  have hu : u ∈ D := hInv t (J v)
  let x := compactAverage F r T i hi I e hc u w
  have hx : x ∈ D :=
    integral_mem_of_isClosed D (Submodule.isClosed_topologicalClosure _)
      (integrable_compactAverage F r T i hi I e hc u w)
      (fun k => D.smul_mem _ (hInv (compactParameter F r k) ⟨u, hu⟩))
  let xD : D := ⟨x, hx⟩
  have hxf : Langlands.IsSmoothVector σ xD := by
    obtain ⟨L, hL⟩ := (R).finiteRepresentation_isSmooth v
    refine ⟨L, fun z => Subtype.ext ?_⟩
    have hFix : ρ (jf z.val) (j v) = j v :=
      (congrArg Subtype.val (hJf z.val v)).symm.trans (congrArg j (hL z))
    have hFinite : jf z.val = ofFinite F G ((finiteHomeomorph F n).symm z.val) := by
      apply (m).injective
      change m ((m).symm (AdelicGL.ofFinite F n z.val)) = _
      rw [adelicHomeomorph_ofFinite, (m).apply_symm_apply, (finiteHomeomorph F n).apply_symm_apply]
    have hComm (b : InfiniteAdelicGL F n) :
        jf z.val * archimedeanAdelicHom F r b = archimedeanAdelicHom F r b * jf z.val := by
      rw [hFinite, archimedeanAdelicHom_apply]
      exact ofFinite_mul_archimedeanAdelicPoint F r _ b
    have hFixT : ρ (jf z.val) u = u := by
      change ρ (jf z.val) (ρ t (j v)) = ρ t (j v)
      calc
        _ = ρ (jf z.val * t) (j v) := (rightAction_mul_apply F r T i hi I e hc _ _ _).symm
        _ = ρ (t * jf z.val) (j v) := congrArg (fun y => ρ y (j v)) (hComm a)
        _ = _ := (rightAction_mul_apply F r T i hi I e hc _ _ _).trans (congrArg (ρ t) hFix)
    change ρ (jf z.val) x = x
    unfold x
    rw [compactAverage_apply, integral_rightTranslate F r T i hi I e hc]
    apply integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    rw [map_smul]
    congr 1
    let b := archimedeanAdelicHom F r k.val
    change ρ (jf z.val) (ρ b u) = ρ b u
    calc
      _ = ρ (jf z.val * b) u := (rightAction_mul_apply F r T i hi I e hc _ _ _).symm
      _ = ρ (b * jf z.val) u := congrArg (fun y => ρ y u) (hComm k.val)
      _ = _ := (rightAction_mul_apply F r T i hi I e hc _ _ _).trans (congrArg (ρ b) hFixT)
  have hxk : IsFiniteVector τ xD := by
    let c : τ.IntertwiningMap (compactAction F r T i hi I e hc) :=
      ⟨D.subtype, fun k => LinearMap.ext fun z => rfl⟩
    exact (isFiniteVector_map_iff c Subtype.val_injective xD).mp
      (isFiniteVector_compactAverage F r T i hi I e hc u hw)
  obtain ⟨z, hz⟩ := (jointVectorRecovery_of_dense b hb (R).finiteRepresentation_compactRepresentation
    (R).finiteRepresentation_isSmooth (R).compactRepresentation_isFiniteVector
    OperatorRealization.exists_compact_openSubgroup_le S.isJointlyAdmissible σ τ
    (fun d => hInner (jf d)) (fun k => hInner (jk k)) J (rangeClosureEmbedding_denseRange j)
    (fun _ _ => rfl) hJf hJk xD).mp ⟨hxf, hxk⟩
  have hz' : j z = x := congrArg Subtype.val hz
  obtain ⟨f, hf, hfv⟩ := hj v
  obtain ⟨g, hg, hgz⟩ := hj z
  let bK : C(K∞, A) := ⟨fun k => compactParameter F r k * t,
    (compactParameter F r).continuous.mul continuous_const⟩
  have hwc : HasCompactSupport w := HasCompactSupport.of_compactSpace _
  let := secondCountableTopology_infiniteAdelicGL F r
  let : SecondCountableTopology K∞ :=
    TopologicalSpace.secondCountableTopology_induced _ (InfiniteAdelicGL F n)
      (fun k : K∞ => (k : InfiniteAdelicGL F n))
  obtain ⟨_, hAvg⟩ :=
    groupSchemeQuotientL2IntegratedRepresentative F G T i hi I e hc μK bK w hwc (j v) f hfv
  have hBochner : x = ∫ k, w k • ρ (bK k) (j v) ∂μK := by
    unfold x
    rw [compactAverage_apply]
    apply integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    exact congrArg (w k • ·) ((rightAction_mul_apply F r T i hi I e hc _ _ _).symm)
  have hEq : g = weightedQuotientOrbitIntegral F G T i μK bK w hwc f := by
    let := haarQuotientMeasure_isOpenPosMeasure F G T i hi I e hc
    apply ContinuousMap.ext
    rw [hz', hBochner] at hgz
    exact congrFun (Measure.eq_of_ae_eq (hgz.symm.trans hAvg) g.continuous
      (weightedQuotientOrbitIntegral F G T i μK bK w hwc f).continuous)
  have hEval (v' : S.Space) (f' : C(Q, ℂ))
      (he : continuousGeneralLinearEquiv F n (positiveQuotientContinuousPullback F G T i f') =
        (R).toContinuous v') (x : A) : value v' x =
      f' (LeftCosetSpace.mk (positiveRationalSubgroup F G T i) x) := by
    rw [show value v' x = ContinuousRationalFunctions.evaluate F n ((R).toContinuous v') (m x) from rfl, ← he]
    exact evaluate_continuousGeneralLinearEquiv_at_point F n _ x
  refine ⟨z, fun x => ?_⟩
  rw [hEval z g hg, hEq, weightedQuotientOrbitIntegral_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun k =>
    congrArg (w k * ·) (hEval v f hf (x * bK k)).symm)

end Langlands.Automorphic.DiscreteHeckeIsolation
