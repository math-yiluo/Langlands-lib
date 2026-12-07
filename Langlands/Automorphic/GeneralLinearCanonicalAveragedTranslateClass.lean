import Langlands.Automorphic.GeneralLinearCuspidalDatumAveragedPacketTranslation
import Langlands.Automorphic.GroupSchemeQuotientL2IntegratedRepresentative
import Langlands.Global.AdelicHaarUnimodularityProof

/-! # Compact averages of translates of continuous classes in canonical `L²([GL_n])`

The average over the archimedean standard compact subgroup, against a continuous weight, of the
right translates by `κ a` of the class of a continuous rational-invariant function `f` is the
class of the continuous function `g ↦ ∫ w(κ) f(g κ a) dκ`. -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis
  AdelicGroupPoints GeneralLinearGroupPoints PositiveRealTorus RestrictionSplitCentre

private local instance averagedClassGLAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  isAffine_groupScheme (Fin n) _

private local instance averagedClassGLFiniteType (F : Type) [Field F] (n : ℕ) :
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
local notation "m" => adelicHomeomorph F (r + 1)

private local instance : MeasurableSpace K∞ := borel _
private local instance : BorelSpace K∞ := ⟨rfl⟩

/-- **Compact averages of translates of continuous classes.** If `v` is the canonical `L²` class
of a continuous rational-invariant function `f`, then for every continuous weight `w` on the
archimedean standard compact subgroup and every adelic point `a`, the average
`∫ w(κ) act(κ) act(a) v dκ` is the class of a continuous rational-invariant function whose value
at `g` is `∫ w(κ) f(g κ a) dκ`. -/
def CanonicalAveragedTranslateClassStatement : Prop :=
  ∀ (v : V) (f : ContinuousRationalFunctions F (r + 1)),
    IsCanonicalGeneralLinearFormClass F r v f →
    ∀ (w : C(K∞, ℂ)) (a : A), ∃ f' : ContinuousRationalFunctions F (r + 1),
      IsCanonicalGeneralLinearFormClass F r
        (∫ κ, w κ • act (compactParameter F r κ) (act a v) ∂μK) f' ∧
      ∀ g : AdelicGL F (r + 1), ContinuousRationalFunctions.evaluate F (r + 1) f' g =
        ∫ κ, w κ * ContinuousRationalFunctions.evaluate F (r + 1) f
          (g * AdelicGL.ofInfinite F (r + 1) κ.val * m a) ∂μK

set_option synthInstance.maxHeartbeats 400000 in
theorem canonicalAveragedTranslateClass : CanonicalAveragedTranslateClassStatement F r := by
  classical
  intro v f hv w a
  let T := canonicalTorus F G
  let i := canonicalComponent F G
  let split := isSplitComponent_canonicalComponent F G
  let hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let := canonical_finiteIndex F G hG
  obtain ⟨I, hI, ⟨e⟩⟩ := split.isCentralSplitTorus.isSplitSubtorus.1
  let := Fintype.ofFinite I
  let hc := split.1.2
  let : (Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant :=
    adelicHaarUnimodularity.1 F G (hG).smooth (hG).connectedSpace
  let := positiveRationalQuotient_borelSpace F G T i hi I e hc
  obtain ⟨h, hfh, hvh⟩ := hv
  let bK : C(K∞, A) := ⟨fun κ => compactParameter F r κ * a,
    (compactParameter F r).continuous.mul continuous_const⟩
  have hwc : HasCompactSupport w := HasCompactSupport.of_compactSpace _
  have : SecondCountableTopology K∞ := by
    have := secondCountableTopology_infiniteAdelicGL F r
    exact TopologicalSpace.Subtype.secondCountableTopology _
  have : IsProbabilityMeasure μK := inferInstance
  have : IsFiniteMeasure μK := inferInstance
  have : SigmaFinite μK := inferInstance
  have : SFinite μK := inferInstance
  have : IsFiniteMeasureOnCompacts μK := inferInstance
  obtain ⟨hInt, hrep⟩ := groupSchemeQuotientL2IntegratedRepresentative F G T i hi I e hc μK bK w
    hwc ((canonicalL2Equiv F G).symm v) h hvh
  let h' := weightedQuotientOrbitIntegral F G T i μK bK w hwc h
  refine ⟨continuousGeneralLinearEquiv F (r + 1) (positiveQuotientContinuousPullback F G T i h'),
    ⟨h', rfl, ?_⟩, ?_⟩
  · have hR := haarQuotientMeasureRightInvariant F G T i hi I e hc
    have hcomm : ∀ κ : K∞, (canonicalL2Equiv F G).symm
        (w κ • act (compactParameter F r κ) (act a v)) =
        w κ • quotientL2RightAction F G T i _ hR (bK κ) ((canonicalL2Equiv F G).symm v) := by
      intro κ
      rw [map_smul]
      congr 1
      apply (canonicalL2Equiv F G).injective
      rw [LinearIsometryEquiv.apply_symm_apply, canonicalL2Equiv_rightAction F G centralSplitTorusCharacter hG hR,
        LinearIsometryEquiv.apply_symm_apply]
      change act (compactParameter F r κ) (act a v) = act (compactParameter F r κ * a) v
      rw [map_mul]
      rfl
    have hInt' : Integrable (fun κ => w κ • act (compactParameter F r κ) (act a v)) μK := by
      have h1 := ((canonicalL2Equiv F G).toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
        hInt)
      refine h1.congr (Filter.Eventually.of_forall fun κ => ?_)
      change canonicalL2Equiv F G (w κ • quotientL2RightAction F G T i _ hR (bK κ)
        ((canonicalL2Equiv F G).symm v)) = _
      rw [← hcomm, LinearIsometryEquiv.apply_symm_apply]
    have hsymm : (canonicalL2Equiv F G).symm (∫ κ, w κ • act (compactParameter F r κ) (act a v) ∂μK) =
        ∫ κ, w κ • quotientL2RightAction F G T i _ hR (bK κ) ((canonicalL2Equiv F G).symm v) ∂μK := by
      rw [show (canonicalL2Equiv F G).symm
          (∫ κ, w κ • act (compactParameter F r κ) (act a v) ∂μK) =
          ∫ κ, (canonicalL2Equiv F G).symm (w κ • act (compactParameter F r κ) (act a v)) ∂μK from
        ((canonicalL2Equiv F G).symm.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
          hInt').symm]
      exact integral_congr_ae (Filter.Eventually.of_forall hcomm)
    rw [hsymm]
    exact hrep
  · intro g
    rw [← hfh]
    change h' (LeftCosetSpace.mk _ ((m).symm g)) = ∫ κ, w κ *
      h (LeftCosetSpace.mk _ ((m).symm (g * AdelicGL.ofInfinite F (r + 1) κ.val * m a))) ∂μK
    rw [weightedQuotientOrbitIntegral_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun κ => ?_)
    show w κ * h (LeftCosetSpace.rightTranslate _ (bK κ) (LeftCosetSpace.mk _ ((m).symm g))) =
      w κ * h (LeftCosetSpace.mk _ ((m).symm (g * AdelicGL.ofInfinite F (r + 1) κ.val * m a)))
    rw [LeftCosetSpace.rightTranslate_mk]
    congr 3
    apply (m).injective
    change (m) ((m).symm g * (compactParameter F r κ * a)) =
      (m) ((m).symm (g * AdelicGL.ofInfinite F (r + 1) κ.val * m a))
    rw [ContinuousMulEquiv.apply_symm_apply, map_mul, map_mul, ContinuousMulEquiv.apply_symm_apply]
    change g * ((m) ((m).symm (AdelicGL.ofInfinite F (r + 1) κ.val)) * m a) = _
    rw [ContinuousMulEquiv.apply_symm_apply, mul_assoc]

end Langlands.Automorphic.DiscreteHeckeIsolation
