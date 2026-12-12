import Langlands.Covering.KazhdanPatterson.KPTemperedSpectra
import Langlands.Covering.KazhdanPatterson.KPTemperedJacquet
import Langlands.Covering.KazhdanPatterson.KPRefinedJacquetQuotientLengths
import Langlands.Representation.Classification.SupercuspidalSupport

/-! # Quotients on refining the Jacquet shape -/

noncomputable section

namespace Langlands.KazhdanPatterson.TemperedSummand

open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open CategoryTheory MeasureTheory
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (X : KPGenuineSmoothRep.{0, 0} σ D.topology ε)

set_option maxHeartbeats 1300000 in
/-- Relative Jacquet restriction of a quotient yields a quotient for the flattened shape. -/
theorem quotient_refined (B : BlockShape r) (S : BlockRefinement B)
    (Y : KPGenuineLeviSmoothRep.{0, 0} σ D.topology ε B)
    (hq : letI := D.topology; Y.obj.IsQuotient ((kpNormalizedJacquet σ D hn ε B).obj X).obj) :
    letI := D.topology
    ((refinedCoveredFineJacquetFunctor B S σ D hn).obj Y.obj).IsQuotient
      ((kpNormalizedJacquet σ D hn ε (B.flatten S)).obj X).obj := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let I := BlockShape.leviRootSubsetEquiv r (B.flatten S)
  let J := BlockShape.leviRootSubsetEquiv r B
  have hI : kpRootShape r I = B.flatten S := kpRootShape_leviRootSubsetEquiv _ _
  have hJ : kpRootShape r J = B := kpRootShape_leviRootSubsetEquiv _ _
  have hIJ : I ⊆ J := leviRootSubsetEquiv_flatten_subset B S
  let τ := ((kpNormalizedJacquet σ D hn ε B).obj X).obj
  let R := kpLeviJacquet σ D hn hIJ
  let V := SmoothRep.pullback (kpWholeLeviEquiv σ D) X.obj
  let eB := kpNormalizedJacquetShapeIso σ D hn ε J hJ X
  let eC := kpNormalizedJacquetShapeIso σ D hn ε I hI X
  obtain ⟨st⟩ := (kpLeviParabolicStages F r n σ D hn).1 I J Finset.univ hIJ (Finset.subset_univ J)
  let E := refinedCoveredFineJacquetKPLeviIso σ D hn B S hIJ hI hJ τ ≪≫
    R.mapIso eB ≪≫ st.app V ≪≫ eC.symm
  let e := kpShapeLeviEquiv σ D I hI
  let U := ((kpNormalizedJacquet σ D hn ε (B.flatten S)).obj X).obj
  let J := refinedCoveredFineJacquetFunctor.{0, 0} B S σ D hn
  let iso : U ≅ J.obj τ := (SmoothRep.pullbackSymmIso e U).symm ≪≫
    (SmoothRep.pullbackFunctor e.symm).mapIso E.symm ≪≫ SmoothRep.pullbackSymmIso e _
  obtain ⟨q, hq⟩ := hq
  exact ⟨iso.hom ≫ J.map q,
    (Derivative.LevelCalculus.map_surjective_of_exact (refinedCoveredFineJacquet_isExact σ D hn B S)
      q hq).comp (SmoothRep.hom_hom_surjective iso)⟩

set_option maxHeartbeats 1200000 in
/-- On a Jacquet quotient, an eigenvalue of norm at least one in a weakly contracting
direction has norm one and survives on a genuine irreducible quotient. -/
theorem unitQuotient_of_weakEigenvalue (hr : 0 < r) (hi : letI := D.topology; X.obj.IsIrreducible)
    (ht : letI := D.topology
      let Q := σ.Extension ⧸ Subgroup.center σ.Extension
      letI : MeasurableSpace Q := borel Q
      ∀ (μ : Measure Q) [μ.IsHaarMeasure], IsTemperedModCenter X.obj.representation μ)
    (C : BlockShape r) (Y : letI := D.topology; SmoothRep.{0, 0, 0} ℂ (leviPreimage C σ))
    (hq : letI := D.topology; Y.IsQuotient ((kpNormalizedJacquet σ D hn ε C).obj X).obj)
    (z : Subgroup.center (leviPreimage C σ)) (a : Fin C.length → Fˣ)
    (hz : projection σ z.val.val = C.blockScalar F a)
    (ha : Monotone (fun i => ValuativeRel.valuation F (a i : F)))
    (t : ℂ) (ht₁ : 1 ≤ ‖t‖)
    (hv : letI := D.topology; Module.End.HasEigenvalue (Y.representation z.val) t)
    (hblocks : letI := D.topology
      ∀ W : SmoothRep.{0, 0, 0} ℂ (leviPreimage C σ), W.IsQuotient Y →
        ActsByUnit W.representation z.val → UnitBlocks σ C W.representation) :
    HasUnitQuotient σ D hn ε X C := by
  let := D.topology
  let := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let := D.locallyCompactSpace
  let Q := σ.Extension ⧸ Subgroup.center σ.Extension
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  let J := (kpNormalizedJacquet σ D hn ε C).obj X
  have hf := kpNormalizedJacquet_hasFiniteLength_of_isIrreducible σ D hn ε C X hi
  obtain ⟨q, hq⟩ := hq
  have hfY := CentralCharacterQuotient.hasFiniteLength_of_surjective hf q hq
  obtain ⟨W, hw, hwq, hwt⟩ := quotient_of_eigenvalue z hfY t hv
  have hW : W.IsQuotient J.obj := by
    obtain ⟨p, hp⟩ := hwq
    exact ⟨q ≫ p, hp.comp hq⟩
  have he := eigenvalue_of_quotient z hf hw hW t hwt
  have hle := kpTemperedJacquet_norm_le_one σ D hn C hr ε X z a hz ha Measure.haar (ht Measure.haar) t he
  have hg := GenuineSmoothRep.property_of_subquotient _ ε hW.isSubquotient J.property
  exact ⟨⟨W, hg⟩, hw, hW, hblocks W hwq ⟨t, le_antisymm hle ht₁, hwt⟩⟩

end Langlands.KazhdanPatterson.TemperedSummand
