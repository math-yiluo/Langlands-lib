import Langlands.Global.AdelicFiniteVolumeProof
import Langlands.Global.AdelicNestedRadicalHaar
import Langlands.Global.AdelicNormOneQuotientIso
import Langlands.Global.AdelicRelativeCorootIwasawaMeasure
import Langlands.Global.AdelicTopEisensteinContinuation

/-! # The common Haar normalization at the full parabolic -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints PositiveRealTorus AdelicSubgroupPoints
  AdelicGroupPoints.ParabolicIwasawaMeasure

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (fam : StandardParabolicFamily F G)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)

local notation "J" => fam.top
local notation "M" => fam.M J
local notation "p" => fam.p J
local notation "l" => fam.l J
local notation "a" => fam.a J
local notation "R" => SubgroupFunctor.range (fam.iU J ≫ p)
local notation "B" => relativePositiveSubgroup (l ≫ p) a
local notation "X" => (fam.relativeSimpleRoots J → ℝ)
local notation "dN" => normalizedHaarMeasure F G R
local notation "ΓP" => parabolicRationalNormOneSubgroup (F := F) p
local notation "dP" => LeftCosetSpace.haarQuotientMeasure ΓP
  (isDiscrete_parabolicRationalNormOneSubgroup p)
local notation "ΓG" => rationalNormOneSubgroup F G
local notation "dg" => normOneRationalQuotientHaarMeasure F G
local notation "dM" => normOneRationalQuotientHaarMeasure F M
local notation "dK" => compactHaarProbability F G K hK.isCompact

local instance : IsIso p := fam.isIso_topParabolic
local instance : IsClosedImmersion (p).hom.hom.left := fam.isClosedImmersion_p J
local instance : IsAffineHom (M).X.hom := (fam.isCompatible J).levi.isConnectedReductive.isAffineHom

private theorem topRationalNormOne_eq : ΓP = ΓG := by
  apply le_antisymm (fam.parabolicRationalNormOneSubgroup_le J)
  intro x hx
  let e := asIso p
  obtain ⟨y, rfl⟩ := (normOnePointsIso e).surjective x
  exact ⟨y, (normOnePointsIso_rational e y).mp hx, rfl⟩

/-- The common Iwasawa weight at the full parabolic is the inverse of the Haar factor
in the transport from the full Levi pairing. The two factors may be read from the
corresponding formulas on the constant functions. -/
def TopCorootHaarNormalizationStatement : Prop :=
  ∀ (da : Measure B), SigmaFinite da → ∀ (c : ℝ≥0),
  MeasurePreserving (fam.relativeSplitCoordinatesEquiv J).symm (c • (volume : Measure X)) da →
  MeasurePreserving (fam.characteristicShellCoordinates J hK)
    (fam.characteristicShellCoordinateMeasure J hK dN da) dP →
  ∀ t : ℝ, (dM Set.univ).toReal = t * (dg Set.univ).toReal → (c : ℝ) = t⁻¹

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 120000 in
theorem topCorootHaarNormalization : fam.TopCorootHaarNormalizationStatement hK := by
  classical
  intro da hsf c hChart hCoord t ht
  let : SigmaFinite da := hsf
  let : IsEmpty (fam.relativeSimpleRoots J : Type) :=
    ⟨fun root => (Finset.mem_filter.mp root.property).2
      ((ArthurTruncation.mem_simpleFinset _ _).mp (Finset.mem_filter.mp root.property).1)⟩
  let : Subsingleton B := (fam.relativeSplitCoordinatesEquiv J).injective.subsingleton
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G R) :=
    fam.compactSpace_radicalRationalQuotient J
  let : IsProbabilityMeasure dK := compactHaarProbability_isProbabilityMeasure _ _ _ _
  have hda : da univ = c := by
    have h := hChart.measure_preimage (s := univ) MeasurableSet.univ
    simpa only [Set.preimage_univ, Measure.volume_pi_eq_dirac (0 : X), Measure.smul_apply,
      ENNReal.smul_def, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), mul_one] using h.symm
  have hDensity : relativePositiveDensity p l a = (1 : B → ℝ≥0∞) := by
    funext x
    rw [Subsingleton.elim x (1 : B)]
    simp [relativePositiveDensity, inverseModulus, parameterPower]
  have hQuotientMass (H₁ H₂ : Subgroup (normOneSubgroup F G))
      (h₁ : IsDiscrete (H₁ : Set (normOneSubgroup F G)))
      (h₂ : IsDiscrete (H₂ : Set (normOneSubgroup F G))) (h : H₁ = H₂) :
      LeftCosetSpace.haarQuotientMeasure H₁ h₁ univ =
        LeftCosetSpace.haarQuotientMeasure H₂ h₂ univ := by
    subst H₂
    rfl
  have hg : dP univ = dg univ :=
    hQuotientMass ΓP ΓG _ _ fam.topRationalNormOne_eq
  have hM : dM univ =
      (Measure.haar : Measure (normOneSubgroup F M))
        (LeftCosetSpace.fundamentalDomain (rationalNormOneSubgroup F M)
          (isDiscrete_rationalNormOneSubgroup F M)) := by
    unfold normOneRationalQuotientHaarMeasure LeftCosetSpace.haarQuotientMeasure
      LeftCosetSpace.discreteQuotientMeasure
    rw [LeftCosetSpace.quotientMeasure_univ]
  have hMass := hCoord.measure_preimage (s := univ) MeasurableSet.univ
  have hm : (c : ℝ≥0∞) * dM univ = dg univ := by
    simpa only [Set.preimage_univ, characteristicShellCoordinateMeasure, ← Set.univ_prod_univ,
      Measure.prod_prod, Measure.restrict_apply_univ, hDensity, withDensity_one, hda,
      normalizedHaarMeasure_fundamentalDomain, measure_univ, one_mul, mul_one,
      hM, hg] using hMass
  let : IsFiniteMeasure dg :=
    AdelicSiegelFactors.isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive
      F G fam.connectedReductive
  have hne : (dg univ).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr
    ⟨Measure.measure_univ_ne_zero.mpr (normOneRationalQuotientHaarMeasure_ne_zero F G), measure_ne_top _ _⟩
  have hr := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ht, ← mul_assoc] at hr
  have hct : (c : ℝ) * t = 1 := (mul_left_inj' hne).mp (hr.trans (one_mul _).symm)
  exact eq_inv_of_mul_eq_one_left hct

end Langlands.Global.StandardParabolicFamily
