import Langlands.Endoscopy.Weighted.ReductionHaar
import Langlands.Endoscopy.Weighted.TorusPositiveProof
import Langlands.Analysis.Local.CompactOpenIndexHaarProof
import Langlands.AlgebraicGeometry.PointTopology.RationalPointHaarProof

/-! # Normalization by the positive mass of a torus -/

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped CategoryTheory.MonObj ValuativeRel NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open Langlands.Plancherel

namespace Langlands.Endoscopy.Weighted

universe u

private lemma haar_open_compact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (P : Subgroup G) (ho : IsOpen (P : Set G))
    (hc : IsCompact (P : Set G)) (c : ℝ≥0) (hc₀ : 0 < c) :
    ∃! mu : Measure G, mu.IsHaarMeasure ∧ mu (P : Set G) = ↑c := by
  let L : PositiveCompacts G := ⟨⟨P, hc⟩, by rw [ho.interior_eq]; exact ⟨1, P.one_mem⟩⟩
  change ∃! mu : Measure G, mu.IsHaarMeasure ∧ mu L = ↑c
  refine ⟨(c : ℝ≥0∞) • haarMeasure L, ⟨IsHaarMeasure.smul _
    (ENNReal.coe_ne_zero.mpr hc₀.ne') ENNReal.coe_ne_top, ?_⟩, ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul, haarMeasure_self, mul_one]
  · rintro mu ⟨hmu, hmass⟩
    rw [haarMeasure_unique mu L, hmass]

/-- The reduction measure exists uniquely, with its mass on every bigger compact subgroup. -/
theorem reductionHaar {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffine T.X.left] {X : Type*} [AddCommGroup X] (e : X ≃ₗ[ℤ] geometricCharacters T)
    (hT : IsTorus T.toGrp) : ReductionHaarStatement e hT := by
  let : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  let : MeasurableSpace (rationalPoints T.toGrp) := borel (rationalPoints T.toGrp)
  have : Smooth T.toGrp.X.hom := hT.smooth
  let : BorelSpace (rationalPoints T.toGrp) := ⟨rfl⟩
  let : IsTopologicalGroup (rationalPoints T.toGrp) := rationalPoint_isTopologicalGroup F T.toGrp
  let : T2Space (rationalPoints T.toGrp) := rationalPoint_t2Space F T.toGrp
  let : LocallyCompactSpace (rationalPoints T.toGrp) := rationalPoint_locallyCompactSpace F T.toGrp
  let : SecondCountableTopology (rationalPoints T.toGrp) :=
    rationalPoint_secondCountableTopology F T.toGrp
  let P := torusPositive T hT
  obtain ⟨ho, hp, hPK, _⟩ := torusPositive_properties T hT
  have hc : IsCompact (P : Set (rationalPoints T.toGrp)) :=
    isCompact_iff_compactSpace.mpr hp.compactSpace
  have hpos : 0 < reductionMass e := by
    apply NNReal.rpow_pos
    exact_mod_cast (Nat.zero_lt_one.trans (LocalField.residueCardinality_gt_one F))
  refine ⟨hpos, haar_open_compact P ho hc _ hpos, torusNormKernelCompactness F T.toGrp hT,
    hPK, ?_⟩
  intro V hV
  refine ⟨compactSubgroup_le_rationalCommonNormKernel T.toGrp V hV, ?_⟩
  intro hPV
  have := Haar.finiteIndex_subgroupOf_compact_open V P hV ho
  refine ⟨Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := P.subgroupOf V)), ?_⟩
  rintro mu ⟨hmu, he⟩
  rw [← Haar.relIndex_mul_measure mu V P hV (Subgroup.isOpen_mono hPV ho) ho hPV, he]

end Langlands.Endoscopy.Weighted
