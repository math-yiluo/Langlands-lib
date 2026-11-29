import Langlands.Global.AdelicNestedSplitDensity
import Langlands.Global.AdelicCharacteristicShellMeasure

/-! # Coroot Lebesgue normalization in the relative Iwasawa formulas -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints AdelicGroupPoints.ParabolicIwasawaMeasure
  PositiveRealTorus AdelicSubgroupPoints

/-- Transport a density by a measure-preserving change of variables. -/
theorem measurePreserving_withDensity_comp {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y} {dx : Measure X} {dy : Measure Y}
    (hf : MeasurePreserving f dx dy) {δ : Y → ℝ≥0∞} (hδ : Measurable δ) :
    MeasurePreserving f (dx.withDensity (δ ∘ f)) (dy.withDensity δ) := by
  refine ⟨hf.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hf.measurable hs, withDensity_apply _ (hf.measurable hs), withDensity_apply _ hs]
  exact hf.setLIntegral_comp_preimage hs hδ

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)

local notation "P" => fam.P J
local notation "M" => fam.M J
local notation "p" => fam.p J
local notation "l" => fam.l J
local notation "u" => fam.iU J
local notation "a" => fam.a J
set_option quotPrecheck false in
local notation "hM" => (fam.isCompatible J).levi.isConnectedReductive
set_option quotPrecheck false in
local notation "ha" => (fam.isCompatible J).splitComponent
local notation "hU" => fam.isUnipotentRadical J
local notation "rad" => SubgroupFunctor.range (u ≫ p)
local notation "N" => adelicPoints F G rad
local notation "B" => relativePositiveSubgroup (l ≫ p) a
local notation "X" => (fam.relativeSimpleRoots J → ℝ)
local notation "M₁" => normOneSubgroup F M
local notation "G₁" => normOneSubgroup F G
local notation "Γ" => parabolicRationalNormOneSubgroup p
local notation "dn" => normalizedHaarMeasure F G rad
local notation "dk" => compactHaarProbability F G K hK.isCompact
local notation "e" => fam.relativeSplitCoordinatesEquiv J

local instance : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J
local instance : IsAffineHom (fam.M J).X.hom := (hM).isAffineHom
local instance : IsIso (subgroupMultiplication (fam.l J) (fam.iU J)) :=
  Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication
    (⟨⟨fam.T, fam.i, fam.ν, J.val, fam.f J⟩, fam.isCompatible J⟩ :
      ParabolicRootPresentation (fam.p J) (fam.l J) (fam.a J)) fam.connectedReductive
    (fam.isUnipotentRadical J)

/-- The relative Iwasawa multiplication with the split point given in coroot coordinates. -/
def relativeCorootGroupCoordinates (x : (N × (X × M₁)) × K) : G₁ :=
  normOneRelativeParabolicGroupCoordinates p u l hU a hM ha hK.isCompact
    ((x.1.1, ((e).symm x.1.2.1, x.1.2.2)), x.2)

/-- The group coordinate product before its positive normalizing scalar. -/
def relativeCorootGroupMeasure : Measure ((N × (X × M₁)) × K) :=
  ((dn).prod (((volume : Measure X).withDensity (fam.relativeSplitCoordinateDensity J)).prod
    (Measure.haar : Measure M₁))).prod dk

theorem relativeCorootGroupCoordinates_val (x : (N × (X × M₁)) × K) :
    (fam.relativeCorootGroupCoordinates J hK x).val =
      x.1.1.val * (fam.relativeSplitAdelicPoint J x.1.2.1 * map F M G (l ≫ p) x.1.2.2.val) * x.2.val :=
  normOneRelativeParabolicGroupCoordinates_val p u l hU a hM ha hK.isCompact _

/-- A positive scalar normalizes the coroot-coordinate group measure, with the same
split Haar choice as in the rational parabolic quotient formula. -/
def RelativeCorootIwasawaMeasureStatement : Prop :=
  ∃ da : Measure B, da.IsHaarMeasure ∧ SigmaFinite da ∧ ∃ c : ℝ≥0, 0 < c ∧
    MeasurePreserving (e).symm (c • (volume : Measure X)) da ∧
    MeasurePreserving (fam.relativeCorootGroupCoordinates J hK)
      ((c : ℝ≥0∞) • fam.relativeCorootGroupMeasure J hK) (Measure.haar : Measure G₁) ∧
    MeasurePreserving (fam.characteristicShellCoordinates J hK)
      (fam.characteristicShellCoordinateMeasure J hK dn da)
      (LeftCosetSpace.haarQuotientMeasure Γ (isDiscrete_parabolicRationalNormOneSubgroup p))

set_option maxHeartbeats 2500000 in
theorem relativeCorootIwasawaMeasure : fam.RelativeCorootIwasawaMeasureStatement J hK := by
  obtain ⟨⟨ζ, hζ⟩, hcompare⟩ := standardCocharacter F G fam.connectedReductive fam.T fam.i
    fam.maximalSplit fam.ν fam.generic J.val J.property
  let χ := CommGroupScheme.groupHom ζ ≫ fam.i
  have hP : (Dynamic.parabolic χ).IsRepresentedBy p := by
    rw [← (hcompare ζ hζ).1, ← (fam.isCompatible J).parabolic_eq]
    exact (fam.isCompatible J).parabolic.isClosedSubgroup.isRepresentedBy_range
  have hN : (Dynamic.unipotent χ).IsRepresentedBy (u ≫ p) := by
    rw [← (hcompare ζ hζ).2.2, ← fam.range_radical_eq_standardUnipotent J]
    exact IsClosedSubgroup.isRepresentedBy_range (fam.closedU J)
  let : IsClosed (N : Set (AdelicGroupPoints F G)) := isClosed_adelicPoints_range F G (u ≫ p)
  let : LocallyCompactSpace N := (isClosed_adelicPoints_range F G (u ≫ p)).locallyCompactSpace
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G rad) :=
    fam.compactSpace_radicalRationalQuotient J
  let : (dn).IsHaarMeasure := isHaarMeasure_normalizedHaarMeasure rad
  obtain ⟨da, hda, hsf, hGroup, hQuotient⟩ := relativeParabolicMeasure p u l hU a hM ha
    fam.connectedReductive hP hN (fam.isIwasawaCompact_index hK J) dn
  obtain ⟨c, hc, hchart⟩ := fam.exists_measurePreserving_relativeSplitCoordinatesEquiv J da hda
  refine ⟨da, hda, hsf, c, hc, hchart, ?_, ?_⟩
  · let : SigmaFinite da := hsf
    let δ := relativePositiveDensity p l a
    have hδ : Measurable δ := ENNReal.measurable_ofReal.comp ((continuous_inverseModulus l).measurable.comp
      ((positivePointMap F M (fam.A J) a).continuous.measurable.comp measurable_subtype_coe))
    have hW := measurePreserving_withDensity_comp hchart hδ
    change MeasurePreserving (e).symm
      (((c : ℝ≥0∞) • (volume : Measure X)).withDensity (fam.relativeSplitCoordinateDensity J))
      (da.withDensity δ) at hW
    rw [withDensity_smul_measure] at hW
    have hC := ((MeasurePreserving.id dn).prod (hW.prod (MeasurePreserving.id (Measure.haar : Measure M₁)))).prod
      (MeasurePreserving.id dk)
    rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_smul_left] at hC
    exact hGroup.comp hC
  · exact ⟨measurable_normOneRelativeParabolicQuotientCoordinates p u l hU a hM ha hK.isCompact,
      hQuotient.symm⟩

end Langlands.Global.StandardParabolicFamily
