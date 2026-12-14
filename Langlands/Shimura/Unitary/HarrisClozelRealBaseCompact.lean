import Langlands.Shimura.Unitary.HarrisClozelRealBaseSummand
import Langlands.TraceFormula.CanonicalCompactL2Decomposition

/-! # Integrated operators of the regrouped right action -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

open NumberField MeasureTheory Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula Langlands.TraceFormula.L2Factorization
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Shimura.HarrisClozel

variable {E F A : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [FiniteDimensional E A]
  (hG : IsConnectedReductive (divisionGroup (E := F) (A := A)))

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Ge" => divisionGroup (E := E) (A := A)
local notation "regroup" => divisionRealBaseAdelicEquiv (E := E) (F := F) (A := A)
local notation "L2d" => Lp ℂ 2 (canonicalMeasure F Gd)
local notation "act" => divisionRealBaseRightAction (E := E) hG

open MeasureTheory.Measure Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.QuotientIntegration
open scoped CompactlySupported

/-- The measure on the regrouped division group giving the original trace normalization. -/
def divisionRealBaseHaar : Measure (AdelicGroupPoints E Ge) := Measure.map regroup Measure.haar

local notation "νd" => divisionRealBaseHaar (E := E) (F := F) (A := A)

theorem divisionRealBaseHaar_isHaarMeasure : (νd).IsHaarMeasure :=
  (regroup).isHaarMeasure_map Measure.haar

theorem divisionRealBaseHaar_integrable (f : AdelicGroupPoints E Ge → ℂ) :
    Integrable f νd ↔ Integrable (f ∘ regroup) Measure.haar :=
  (regroup).toHomeomorph.measurableEmbedding.integrable_map_iff

/-- Regrouping changes neither the operator nor its normalization for the transported measure. -/
theorem divisionRealBase_integrated (f : AdelicGroupPoints E Ge → ℂ) (hf : Integrable f νd) :
    integratedIsometricAction νd act (divisionRealBaseRightAction_norm hG)
        (fun x => (divisionRealBaseRightAction_continuous hG x).aestronglyMeasurable) f hf =
      canonicalIntegratedAction F Gd hG (f ∘ regroup)
        ((divisionRealBaseHaar_integrable (F := F) f).mp hf) := by
  ext1 x
  change (∫ a, f a • act a x ∂(Measure.map regroup Measure.haar)) =
    ∫ g, f (regroup g) • Rb F Gd hG g x ∂Measure.haar
  rw [show (∫ a, f a • act a x ∂(Measure.map regroup Measure.haar)) =
      ∫ g, f (regroup g) • act (regroup g) x ∂Measure.haar from
    (regroup).toHomeomorph.measurableEmbedding.integral_map (fun a => f a • act a x)]
  apply integral_congr_ae
  filter_upwards with g
  change f (regroup g) • Rb F Gd hG ((regroup).symm (regroup g)) x = _
  rw [ContinuousMulEquiv.symm_apply_apply]

omit [Algebra E F] [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [Algebra E A] [IsScalarTower E F A] [FiniteDimensional E A] in
theorem divisionCanonicalIntegrated_compact (hX : CompactSpace (CanonicalQuotient F Gd))
    (f : C_c(AdelicGroupPoints F Gd, ℂ)) (hf : Integrable f Measure.haar) :
    IsCompactOperator (canonicalIntegratedAction F Gd hG f hf) := by
  let Γ := canonicalRationalSubgroup F Gd
  let hΓ : IsClosed (Γ : Set (AdelicGroupPoints F Gd)) :=
    isClosed_canonicalRationalSubgroup F Gd centralSplitTorusCharacter hG
  let : BorelSpace (CanonicalQuotient F Gd) :=
    canonicalQuotient_borelSpace F Gd centralSplitTorusCharacter hG
  let : IsFiniteMeasure (canonicalMeasure F Gd) :=
    connectedReductiveQuotientFiniteVolume F Gd hG _ _
      (isSplitComponent_canonicalRestrictionComponent F Gd)
  let ν := canonicalSubgroupHaarMeasure F Gd centralSplitTorusCharacter hG
  let : ν.IsHaarMeasure := canonicalSubgroupHaarMeasure_isHaarMeasure F Gd
    centralSplitTorusCharacter hG
  let : SigmaCompactSpace Γ := hΓ.isClosedEmbedding_subtypeVal.sigmaCompactSpace
  let : SigmaFinite ν := inferInstance
  have h := compactQuotientIntegratedHilbertSchmidt Γ hΓ ν Measure.haar (canonicalMeasure F Gd)
    (canonicalMeasure_isCompatible F Gd centralSplitTorusCharacter hG) hX
    (Rb F Gd hG) (norm_Rb F Gd hG) (fun x => (continuous_Rb F Gd hG x).aestronglyMeasurable)
    (fun a x => coeFn_rationalQuotientL2RightTranslate F Gd (canonicalMeasure F Gd)
      (canonicalMeasure_rightInvariant F Gd centralSplitTorusCharacter hG) a x) f hf
  exact hilbertSchmidtCompact L2d L2d _ h

theorem divisionRealBaseRightAction_compact (hX : CompactSpace (CanonicalQuotient F Gd))
    (f : C_c(AdelicGroupPoints E Ge, ℂ)) (hf : Integrable f Measure.haar) :
    IsCompactOperator (integratedIsometricAction Measure.haar act (divisionRealBaseRightAction_norm hG)
      (fun x => (divisionRealBaseRightAction_continuous hG x).aestronglyMeasurable) f hf) := by
  have : (νd).IsHaarMeasure := divisionRealBaseHaar_isHaarMeasure
  let g : C_c(AdelicGroupPoints F Gd, ℂ) :=
    ⟨⟨f ∘ regroup, f.continuous.comp (regroup).continuous⟩,
      f.hasCompactSupport.comp_homeomorph (regroup).toHomeomorph⟩
  have hf' : Integrable f νd := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hg : Integrable g Measure.haar := (divisionRealBaseHaar_integrable (F := F) f).mp hf'
  let r := haarScalarFactor Measure.haar νd
  have hm : Measure.haar = r • νd := isMulLeftInvariant_eq_smul _ _
  have he : integratedIsometricAction Measure.haar act (divisionRealBaseRightAction_norm hG)
      (fun x => (divisionRealBaseRightAction_continuous hG x).aestronglyMeasurable) f hf =
      (r : ℝ) • canonicalIntegratedAction F Gd hG g hg := by
    change _ = (r : ℝ) • canonicalIntegratedAction F Gd hG (f ∘ regroup)
      ((divisionRealBaseHaar_integrable (F := F) f).mp hf')
    rw [← divisionRealBase_integrated hG f hf']
    ext1 x
    change (∫ a, f a • act a x ∂Measure.haar) = (r : ℝ) • ∫ a, f a • act a x ∂νd
    rw [hm, integral_smul_nnreal_measure, NNReal.smul_def]
  rw [he]
  exact (divisionCanonicalIntegrated_compact hG hX g hg).smul (r : ℝ)

end Langlands.Shimura.HarrisClozel
