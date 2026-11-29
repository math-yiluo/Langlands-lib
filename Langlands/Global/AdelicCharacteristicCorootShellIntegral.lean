import Langlands.Global.AdelicRelativeCorootIwasawaMeasure
import Langlands.Global.AdelicCharacteristicShellIntegral
import Langlands.Global.AdelicCharacteristicSplitVolume

/-! # The normalized characteristic shell integral in coroot coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSubgroupPoints PositiveRealTorus
  AdelicGroupPoints.ParabolicIwasawaMeasure AdelicSiegelFactors ArthurTruncation

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)

local notation "M" => fam.M J
local notation "T" => fam.T
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "B" => relativePositiveSubgroup (fam.l J ≫ fam.p J) (fam.a J)
local notation "X" => (fam.relativeSimpleRoots J → ℝ)
local notation "e" => fam.relativeSplitCoordinatesEquiv J
local notation "Γ" => parabolicRationalNormOneSubgroup (F := F) (fam.p J)
local notation "Q" => LeftCosetSpace Γ
local notation "dQ" => LeftCosetSpace.haarQuotientMeasure Γ (isDiscrete_parabolicRationalNormOneSubgroup (fam.p J))
local notation "rad" => SubgroupFunctor.range (fam.iU J ≫ fam.p J)
local notation "N" => adelicPoints F G rad
local notation "dn" => normalizedHaarMeasure F G rad
local notation "dM" => normOneRationalQuotientHaarMeasure F M
local notation "dk" => compactHaarProbability F G K hK.isCompact
set_option quotPrecheck false in
local notation "KM" => K.comap (map F M G (fam.l J ≫ fam.p J)).toMonoidHom

/-- The split part of a characteristic shell expressed in projected coroot coordinates. -/
def characteristicCorootSplitShell (Tp S : V T) : Set X :=
  fam.relativeSplitVector J ⁻¹' characteristicSplitShell fam.connectedReductive fam.maximalSplit
    fam.coroots J Tp S

include hK in
/-- The inverse coroot chart takes the coroot shell to the actual split height shell. -/
theorem relativeSplitCoordinatesEquiv_symm_preimage_shell (Tp S : V T) :
    (e).symm ⁻¹' fam.characteristicSplitHeightRegion J hK Tp S = fam.characteristicCorootSplitShell J Tp S := by
  ext x
  obtain ⟨t, ht, hlog⟩ := fam.exists_torusPoint_relativeSplitAdelicPoint J x
  change fam.relativeSplitPoint J ((e).symm x) = _ at ht
  unfold characteristicSplitHeightRegion characteristicCorootSplitShell
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, ht, minimalHeight]
  rw [fam.minimalHeight_eq_of_torusLog hK _ _ hlog]

variable (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
  (Standard.leviScheme fam.i fam.ν ∅))

/-- One positive scalar normalizes both the full group Haar pushforward and the
coroot-coordinate integral of the radical-invariant characteristic shell. -/
def CharacteristicCorootShellIntegralStatement : Prop :=
  ∃ c : ℝ≥0, 0 < c ∧
    MeasurePreserving (fam.relativeCorootGroupCoordinates J hK)
      ((c : ℝ≥0∞) • fam.relativeCorootGroupMeasure J hK) (Measure.haar : Measure (normOneSubgroup F G)) ∧
    (IsMaximalCompactSubgroup F M KM → IsRationalCovering C →
      ∀ T₀ Tp S : V T, (∀ α ∈ Δ, 0 ≤ eval T α (Tp - T₀)) → (∀ α ∈ J.val, 0 ≤ eval T α S) →
        ∀ f : Q → ℂ, Measurable f →
          IntegrableOn f (fam.presentedCharacteristicShellLift J hK C T₀ Tp S) dQ →
          (∀ (n : N) (b : B) (m : normOneSubgroup F M) (k : K),
            f (fam.characteristicShellCoordinates J hK ((n, (b, m)), k)) =
              f (fam.characteristicShellCoordinates J hK ((1, (b, m)), k))) →
          (∫ q in fam.presentedCharacteristicShellLift J hK C T₀ Tp S, f q ∂dQ) = (c : ℂ) *
            ∫ k, ∫ x in fam.characteristicCorootSplitShell J Tp S,
              ∫ m in fam.characteristicLeviHeightRegion J hK T₀ Tp,
                fam.normalizedCharacteristicShellLeviFunction J hK f ((e).symm x) k m ∂dM ∂volume ∂dk)

set_option maxHeartbeats 2600000 in
theorem characteristicCorootShellIntegral : fam.CharacteristicCorootShellIntegralStatement J hK C := by
  obtain ⟨da, _, hsf, c, hc, hchart, hgroup, hquotient⟩ := fam.relativeCorootIwasawaMeasure J hK
  let : IsClosed (N : Set (AdelicGroupPoints F G)) := isClosed_adelicPoints_range F G (fam.iU J ≫ fam.p J)
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G rad) :=
    fam.compactSpace_radicalRationalQuotient J
  refine ⟨c, hc, hgroup, fun hKM hcov T₀ Tp S hcut hS f hf hi hinv => ?_⟩
  have hsh := fam.characteristicShellIntegral_fixedMeasure J hK C dn da
    (isHaarMeasure_normalizedHaarMeasure rad) hsf (normalizedHaarMeasure_fundamentalDomain rad)
    hquotient hKM hcov T₀ Tp S hcut hS f hf hi hinv
  rw [hsh, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun k => ?_
  have hfinite := (standardLeviCentralDirections.1 F G fam.connectedReductive T fam.i
    fam.maximalSplit fam.ν fam.generic J.val J.property).2.1
  let : Module.Finite ℝ (V T) := hfinite
  let : Module.Free ℝ (V T) := Module.Free.of_divisionRing ℝ (V T)
  let eT := (Module.finBasis ℝ (V T)).equivFun
  have hb := (fam.characteristicSplitVolume J hK eT).1 Tp S
  have hchart' : MeasurePreserving (e).symm ((c : ℝ≥0∞) • (volume : Measure X)) da := hchart
  have hres := hchart'.restrict_preimage hb
  rw [fam.relativeSplitCoordinatesEquiv_symm_preimage_shell J hK Tp S, Measure.restrict_smul] at hres
  let Fk (b : B) := ∫ m in fam.characteristicLeviHeightRegion J hK T₀ Tp,
    fam.normalizedCharacteristicShellLeviFunction J hK f b k m ∂dM
  change (∫ b in fam.characteristicSplitHeightRegion J hK Tp S, Fk b ∂da) = (c : ℂ) *
    ∫ x in fam.characteristicCorootSplitShell J Tp S, Fk ((e).symm x)
  rw [← hres.integral_comp (e).symm.toMeasurableEquiv.measurableEmbedding Fk,
    integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul]

end Langlands.Global.StandardParabolicFamily
