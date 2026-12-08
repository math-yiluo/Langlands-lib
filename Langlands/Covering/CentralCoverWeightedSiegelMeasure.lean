import Langlands.Covering.CentralCoverLocalFinitenessStatement
import Langlands.Covering.CentralCoverRationalQuotient
import Langlands.Global.AdelicLocalFinitenessSiegelFrame
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # Weighted Siegel measures on finite central coverings -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Set Topology
open scoped CategoryTheory.MonObj ENNReal NNReal

namespace Langlands.Covering.CentralCover

open Langlands.Global AdelicGroupPoints LeftCosetSpace WeightedSiegel

private theorem measurePreserving_withDensity_comp {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {mX : Measure X} {mY : Measure Y} {f : X → Y} (hf : MeasurePreserving f mX mY)
    {w : Y → ℝ≥0∞} (hw : Measurable w) :
    MeasurePreserving f (mX.withDensity (w ∘ f)) (mY.withDensity w) := by
  refine ⟨hf.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hf.measurable hs, withDensity_apply _ (hf.measurable hs),
    withDensity_apply _ hs]
  exact (hf.restrict_preimage hs).lintegral_comp hw

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "A" => AdelicGroupPoints F G
local notation "μA" => (Measure.haar : Measure A)

theorem isHaarMeasure_coverHaarMeasure (hπ : IsFiniteCentralCovering π) :
    (coverHaarMeasure hπ).IsHaarMeasure := by
  let : LocallyCompactSpace E := hπ.locallyCompactSpace
  exact inferInstanceAs (Measure.haar : Measure E).IsHaarMeasure

theorem isHaarMeasure_map_coverHaarMeasure (hπ : IsFiniteCentralCovering π) :
    (Measure.map π (coverHaarMeasure hπ)).IsHaarMeasure := by
  let := isHaarMeasure_coverHaarMeasure hπ
  exact Measure.isHaarMeasure_map _ π hπ.isCoveringMap.continuous hπ.surjective
    (isProperMap_iff_tendsto_cocompact.mp hπ.isProperMap).2

/-- The scalar comparing the pushforward of the chosen covering Haar measure
with the chosen adelic Haar measure. -/
def coverHaarScalarFactor (hπ : IsFiniteCentralCovering π) : ℝ≥0 :=
  letI := isHaarMeasure_map_coverHaarMeasure hπ
  Measure.haarScalarFactor (Measure.map π (coverHaarMeasure hπ)) μA

theorem coverHaarScalarFactor_pos (hπ : IsFiniteCentralCovering π) :
    0 < coverHaarScalarFactor hπ := by
  let := isHaarMeasure_map_coverHaarMeasure hπ
  exact Measure.haarScalarFactor_pos_of_isHaarMeasure _ _

theorem map_coverHaarMeasure (hπ : IsFiniteCentralCovering π) :
    Measure.map π (coverHaarMeasure hπ) = (coverHaarScalarFactor hπ : ℝ≥0∞) • μA := by
  let := isHaarMeasure_map_coverHaarMeasure hπ
  exact Measure.isMulLeftInvariant_eq_smul _ _

variable {P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)

local notation "ΓP" => parabolicPrincipalSubgroup F p
local notation "D" => fundamentalDomain ΓP (isDiscrete_parabolicPrincipalSubgroup F p)
local notation "qE" => LeftCosetSpace.mk σ.range

/-- Restriction of the rational splitting to the principal image of the parabolic. -/
def parabolicRationalLift (σ : rationalSubgroup F G →* E) (p : P ⟶ G) :
    parabolicPrincipalSubgroup F p →* E :=
  σ.comp (Subgroup.inclusion (parabolicPrincipalSubgroup_le F p))

omit [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] in
/-- The inverse image of the parabolic domain is a fundamental domain for the
lifted rational parabolic subgroup, with the covering Haar measure. -/
theorem isFundamentalDomain_preimage_parabolic (hπ : IsFiniteCentralCovering π)
    (hσ : IsRationalLift π σ) :
    IsFundamentalDomain (parabolicRationalLift σ p).range (π ⁻¹' D) (coverHaarMeasure hπ) := by
  have hD := measurableSet_fundamentalDomain ΓP (isDiscrete_parabolicPrincipalSubgroup F p)
  refine IsFundamentalDomain.mk'
    (hD.preimage hπ.isCoveringMap.continuous.measurable).nullMeasurableSet ?_
  exact existsUnique_mul_mem_preimage (s := parabolicRationalLift σ p)
    (fun q => hσ ((Subgroup.inclusion (parabolicPrincipalSubgroup_le F p)) q))
    (fundamentalDomain_unique ΓP (isDiscrete_parabolicPrincipalSubgroup F p))

/-- Covering Haar measure on the lifted parabolic domain with the pulled-back
Siegel chamber density. -/
def coverFrameMeasure (hπ : IsFiniteCentralCovering π) (ell : RealCharacterDual F P → ℝ)
    (S : Set (RealCharacterDual F P)) : Measure E :=
  ((coverHaarMeasure hπ).restrict (π ⁻¹' D)).withDensity (chamberDensity F p hK ell S ∘ π)

/-- The weighted measure on the covering rational quotient. -/
def coverAutomorphicMeasure (hπ : IsFiniteCentralCovering π) (σ : rationalSubgroup F G →* E)
    (ell : RealCharacterDual F P → ℝ) (S : Set (RealCharacterDual F P)) :
    Measure (LeftCosetSpace σ.range) :=
  Measure.map (LeftCosetSpace.mk σ.range) (coverFrameMeasure hK hπ ell S)

omit [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] in
theorem measurePreserving_coverFrameToAutomorphic (hπ : IsFiniteCentralCovering π)
    (ell : RealCharacterDual F P → ℝ) (S : Set (RealCharacterDual F P)) :
    MeasurePreserving qE (coverFrameMeasure hK hπ ell S) (coverAutomorphicMeasure hK hπ σ ell S) :=
  ⟨measurable_mk _, rfl⟩

omit [LocallyOfFiniteType G.X.hom] in
private theorem measurable_chamberDensity (ell : RealCharacterDual F P → ℝ)
    (hell : Continuous ell) (S : Set (RealCharacterDual F P))
    (hS : @MeasurableSet _ (borel _) S) :
    Measurable (chamberDensity F p hK ell S) := by
  let : MeasurableSpace (RealCharacterDual F P) := borel _
  let : BorelSpace (RealCharacterDual F P) := ⟨rfl⟩
  exact (ENNReal.continuous_ofReal.comp ((continuous_const.mul
    (hell.comp hK.continuous_height)).rexp)).measurable.indicator
    (hK.continuous_height.measurable hS)

theorem map_coverFrameMeasure (hπ : IsFiniteCentralCovering π)
    (ell : RealCharacterDual F P → ℝ) (hell : Continuous ell)
    (S : Set (RealCharacterDual F P)) (hS : @MeasurableSet _ (borel _) S) :
    Measure.map π (coverFrameMeasure hK hπ ell S) =
      (coverHaarScalarFactor hπ : ℝ≥0∞) • frameMeasure hK ell S := by
  have hπμ : MeasurePreserving π (coverHaarMeasure hπ)
      ((coverHaarScalarFactor hπ : ℝ≥0∞) • μA) :=
    ⟨hπ.isCoveringMap.continuous.measurable, map_coverHaarMeasure hπ⟩
  have hD := measurableSet_fundamentalDomain ΓP (isDiscrete_parabolicPrincipalSubgroup F p)
  have h := (measurePreserving_withDensity_comp (hπμ.restrict_preimage hD)
    (measurable_chamberDensity hK ell hell S hS)).map_eq
  simpa only [coverFrameMeasure, frameMeasure, Measure.restrict_smul,
    withDensity_smul_measure] using h

/-- Both weighted automorphic measures use the same scalar as the ambient
Haar pushforward. -/
theorem map_coverAutomorphicMeasure (hπ : IsFiniteCentralCovering π)
    (hσ : IsRationalLift π σ) (ell : RealCharacterDual F P → ℝ) (hell : Continuous ell)
    (S : Set (RealCharacterDual F P)) (hS : @MeasurableSet _ (borel _) S) :
    Measure.map (rationalQuotientProjection hσ) (coverAutomorphicMeasure hK hπ σ ell S) =
      (coverHaarScalarFactor hπ : ℝ≥0∞) •
        automorphicMeasure F p hK ell (domainHeight F p hK ⁻¹' S) := by
  have hπm : Measurable π := hπ.isCoveringMap.continuous.measurable
  have hproj : Measurable (rationalQuotientProjection hσ) :=
    measurable_from_quotient.mpr ((measurable_mk _).comp hπm)
  rw [coverAutomorphicMeasure, Measure.map_map hproj (measurable_mk _)]
  change Measure.map (LeftCosetSpace.mk (rationalSubgroup F G) ∘ π)
    (coverFrameMeasure hK hπ ell S) = _
  rw [← Measure.map_map (measurable_mk _) hπm, map_coverFrameMeasure hK hπ ell hell S hS,
    Measure.map_smul _ (measurable_mk _).aemeasurable]
  exact congrArg ((coverHaarScalarFactor hπ : ℝ≥0∞) • ·)
    (((measurePreserving_toAutomorphic F p hK ell (domainHeight F p hK ⁻¹' S)).comp
      (measurePreserving_mk_frameMeasure hK ell hell S hS)).map_eq)

end Langlands.Covering.CentralCover
