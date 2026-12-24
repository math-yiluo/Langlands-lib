import Langlands.Endoscopy.CoTempered.PointFlags
import Langlands.Representation.Plancherel.StandardIntertwiningSourceQuotients
import Langlands.Representation.Plancherel.CompactOpenQuotientOrbitVolume
import Langlands.HarmonicAnalysis.HaarLine.Quotient
import Langlands.Analysis.Local.QuotientInvariantComparison
import Langlands.BruhatTits.Unipotent.CompactOpenContainmentProof

/-! # Compact orbit normalization of the Weyl quotient -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open OrderedSubgroupFactorization Haar QuotientIntegration

universe u
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false

section Volume

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G]
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
  (A B : Subgroup G) (hA : IsClosed (A : Set G)) (hB : IsClosed (B : Set G))
  [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace (A.subgroupOf B)] [BorelSpace (A.subgroupOf B)]
  [MeasurableSpace (QuotientSpace (U := A) B)] [BorelSpace (QuotientSpace (U := A) B)]
  (coverA : ∀ a : A, ∃ C : OpenSubgroup A, IsCompact (C : Set A) ∧ a ∈ C)
  (coverB : ∀ b : B, ∃ C : OpenSubgroup B, IsCompact (C : Set B) ∧ b ∈ C)
  (c : ℝ≥0) (hc : c ≠ 0)

local notation "μ₀" => subgroupCompactOpenHaar K hK B hB
local notation "μ₁" => sourceIntersectionHaar K hK A B hA hB
local notation "ν₀" => sourceQuotientMeasure K hK A B hA hB coverA coverB
local notation "J₀" => compactOpenPreimage K B.subtype hB.isClosedEmbedding_subtypeVal
local notation "O₀" => compactOpenQuotientOrbit (A.subgroupOf B) J₀

/-- Quotient Haar measure with prescribed mass on the image of the
compact subgroup cut out by `K`. -/
def flagVolume : Measure (QuotientSpace (U := A) B) := c • ν₀

local notation "V₀" => flagVolume K hK A B hA hB coverA coverB c

private theorem orbit_one : (ν₀) (O₀) = 1 := by
  let := sourceIntersectionHaar_rightInvariant_of_cover K hK A B hA hB coverA
  have h := measureReal_compactOpenQuotientOrbit
    (H := A.subgroupOf B) (hA.preimage continuous_subtype_val) J₀
    (compactOpenPreimage_isCompact K hK B.subtype hB.isClosedEmbedding_subtypeVal)
    μ₀ μ₁ ν₀ (sourceQuotientMeasure_isCompatible K hK A B hA hB coverA coverB)
  change ((ν₀) (O₀)).toReal = ((μ₀) {x : B | (x : G) ∈ K}).toReal /
    ((μ₁) {x : A.subgroupOf B | x.val.val ∈ K}).toReal at h
  rw [subgroupCompactOpenHaar_mass, sourceIntersectionHaar_mass, ENNReal.toReal_one, div_one] at h
  have hfin : (ν₀) (O₀) < ⊤ := (isCompact_compactOpenQuotientOrbit (A.subgroupOf B) J₀
    (compactOpenPreimage_isCompact K hK B.subtype hB.isClosedEmbedding_subtypeVal)).measure_lt_top
  rw [← ENNReal.ofReal_toReal hfin.ne, h, ENNReal.ofReal_one]

theorem flagVolume_orbit : (V₀) (O₀) = c := by
  rw [flagVolume, Measure.smul_apply, orbit_one, ENNReal.smul_def, smul_eq_mul, mul_one]

include hc in
theorem flagVolume_compatible :
    letI := sourceIntersectionHaar_rightInvariant_of_cover K hK A B hA hB coverA
    IsCompatible (A.subgroupOf B) (c • μ₀) μ₁ V₀ := by
  let := sourceIntersectionHaar_rightInvariant_of_cover K hK A B hA hB coverA
  have h := sourceQuotientMeasure_isCompatible K hK A B hA hB coverA coverB
  simpa only [one_smul, div_one, flagVolume] using h.smul_smul hc (one_ne_zero : (1 : ℝ≥0) ≠ 0)

include hc in
theorem flagVolume_positive : (V₀).IsOpenPosMeasure := by
  let := sourceIntersectionHaar_rightInvariant_of_cover K hK A B hA hB coverA
  exact (flagVolume_compatible K hK A B hA hB coverA coverB c hc).isOpenPosMeasure

theorem flagVolume_locallyFinite : IsLocallyFiniteMeasure V₀ := by
  let := hB.locallyCompactSpace
  let := leftQuotient_locallyCompactSpace (A.subgroupOf B)
  unfold flagVolume
  infer_instance

/-- A nonzero regular right invariant measure in any other coordinates
is identified by the one compact orbit volume. -/
theorem eq_flagVolume (ν : Measure (QuotientSpace (U := A) B)) [ν.Regular] (hne : ν ≠ 0)
    (hinv : ∀ b : B, MeasurePreserving (rightTranslate (A.subgroupOf B) b) ν ν)
    (hmass : ν (O₀) = c) : ν = V₀ := by
  let := hB.locallyCompactSpace
  let := sourceIntersectionHaar_rightInvariant_of_cover K hK A B hA hB coverA
  have h := sourceQuotientMeasure_isCompatible K hK A B hA hB coverA coverB
  obtain ⟨d, _, hd⟩ := exists_pos_smul_eq_of_rightInvariant_quotient
    (A.subgroupOf B) (hA.preimage continuous_subtype_val) μ₁ ν ν₀ hne h.nonzero hinv h.right_invariant
  rw [hd, Measure.smul_apply, orbit_one, smul_eq_mul, mul_one] at hmass
  rw [hd, hmass]
  rfl

end Volume

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

open BruhatTits.DynamicUnipotentContainment

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M P U : GroupScheme (Spec (CommRingCat.of F))}
  {p : P ⟶ G} {l : M ⟶ P} {a : A.toGrp ⟶ M} {n : U ⟶ P}
  (r : ParabolicRootPresentation p l a) (hn : LeviSubgroup.IsGeometricUnipotentRadical n)

include r hn in
/-- The cover used at either end of the pulled-back pair is supplied
by contraction of the actual geometric radical. -/
theorem FlagCompact.radical_cover {Z : Subgroup (rationalPoints G)}
    (hZ : Z = (SubgroupFunctor.range (n ≫ p)).rationalPoints) (x : Z) :
    ∃ L : OpenSubgroup Z, IsCompact (L : Set Z) ∧ x ∈ L := by
  rw [r.range_comp_radical_eq hn] at hZ
  subst Z
  obtain ⟨L, hL, hx⟩ := exists_compactOpenSubgroup
    (CommGroupScheme.groupHom r.splitComponentCocharacter ≫ a ≫ l ≫ p) {x} isCompact_singleton
  exact ⟨L, hL, hx (Set.mem_singleton x)⟩

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
