import Langlands.Covering.KazhdanPatterson.KPStandardLeviCuspidality
import Langlands.Covering.KazhdanPatterson.KPUniformRankOneJacquet

/-! # Irreducibility and identification of a coarser covered Jacquet module -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open Classification.SegmentSocleJacquetReduction (eq_uniform_of_size_eq uniformRefinement)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- A shape with sizes divisible by `d` is coarser than the uniform shape with block size `d`.
The corresponding inclusion of root sets gives the stages for normalized Jacquet restriction. -/
theorem kpUniformShape_roots_subset_of_dvd {k d : ℕ} (hd : 0 < d)
    (C : BlockShape (k * d)) (hC : ∀ i, d ∣ C.size i) :
    BlockShape.leviRootSubsetEquiv (k * d) (BlockShape.uniform k d hd) ⊆
      BlockShape.leviRootSubsetEquiv (k * d) C := by
  have hsize (i : Fin C.length) : ∃ t, C.size i = t * d := by
    obtain ⟨t, ht⟩ := hC i
    exact ⟨t, ht.trans (Nat.mul_comm d t)⟩
  choose t ht using hsize
  let S := uniformRefinement hd C t ht
  have hf : C.flatten S = BlockShape.uniform k d hd := by
    apply eq_uniform_of_size_eq hd
    intro j
    obtain ⟨i, rfl⟩ := (C.flattenBlockEquiv S).surjective j
    rw [C.flatten_size_flattenBlockEquiv S i]
    rfl
  have hc := Aubert.cuts_subset_flatten C S
  rw [hf, ← kpRootShape_leviRootSubsetEquiv (k * d) C,
    ← kpRootShape_leviRootSubsetEquiv (k * d) (BlockShape.uniform k d hd),
    kpRootShape_cuts, kpRootShape_cuts] at hc
  exact Finset.compl_subset_compl.mp hc

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n d : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

set_option maxHeartbeats 1500000 in
/-- For a subquotient of a uniform covered cuspidal induction, an irreducible full uniform
Jacquet module forces the Jacquet module at a coarser shape to be irreducible. -/
theorem kpNormalizedJacquet_isIrreducible_at_coarsening
    (hgeo : KPLeviCuspidalGeometricLemmaStatement.{u})
    (hstages : KPLeviParabolicStagesStatement.{u})
    (B C : BlockShape r) (hBC : C.cuts ⊆ B.cuts)
    (hd : 0 < d) (hB : ∀ i, B.size i = d)
    (A : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (V : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (hA : letI := D.topology; IsKPLeviQuasicuspidal σ D hn B A.obj.representation)
    (hV : letI := D.topology;
      SmoothRep.IsSubquotient V.obj ((kpNormalizedInduction σ D hn ε B).obj A).obj)
    (hfull : letI := D.topology; ((kpNormalizedJacquet σ D hn ε B).obj V).obj.IsIrreducible) :
    letI := D.topology
    ((kpNormalizedJacquet σ D hn ε C).obj V).obj.IsIrreducible := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let I := BlockShape.leviRootSubsetEquiv r B
  let J := BlockShape.leviRootSubsetEquiv r C
  have hI : kpRootShape r I = B := kpRootShape_leviRootSubsetEquiv r B
  have hJ : kpRootShape r J = C := kpRootShape_leviRootSubsetEquiv r C
  have hIJ : I ⊆ J := by
    apply Finset.compl_subset_compl.mp
    simpa only [← kpRootShape_cuts, hI, hJ] using hBC
  let hJK := Finset.subset_univ J
  let A' := SmoothRep.pullback (kpShapeLeviEquiv σ D I hI) A.obj
  have hA' : IsKPStandardCuspidal σ D hn I A' := isKPStandardCuspidal_of_shape σ D hn I hI A.obj hA
  have hsize : ∀ i, (kpRootShape r I).size i = d := by rwa [hI]
  let W := SmoothRep.pullback (kpWholeLeviEquiv σ D) V.obj
  let X := (kpLeviJacquet σ D hn hJK).obj W
  let eInd := kpNormalizedInductionShapeIso σ D hn ε I hI A
  have hW := (hV.pullback (kpWholeLeviEquiv σ D)).of_iso_right eInd
  have hX := ExactSmoothTransport.map_isSubquotient (kpLeviJacquet σ D hn hJK)
    (kpLeviJacquet_isExact σ D hn hJK) hW
  have hfull' := (isIrreducible_comp_continuousMulEquiv_iff _ (kpShapeLeviEquiv σ D I hI)).mpr hfull
  let eFull := kpNormalizedJacquetShapeIso σ D hn ε I hI V
  obtain ⟨eStages⟩ := (hstages F r n σ D hn).1 I J Finset.univ hIJ hJK
  have hRX : ((kpLeviJacquet σ D hn hIJ).obj X).IsIrreducible :=
    SmoothRep.isIrreducible_of_iso (eFull ≪≫ (eStages.app W).symm) hfull'
  have hXirr := kpUniformJacquet_isIrreducible_of_obj σ D hn hgeo hstages I J Finset.univ hIJ hJK
    hd hsize A' hA' X hX hRX
  let e := kpNormalizedJacquetShapeIso σ D hn ε J hJ V
  exact (isIrreducible_comp_continuousMulEquiv_iff _ (kpShapeLeviEquiv σ D J hJ)).mp
    (SmoothRep.isIrreducible_of_iso e.symm hXirr)

set_option maxHeartbeats 1500000 in
/-- A nonzero map into a genuine normalized induction identifies an irreducible normalized
Jacquet module with the simple inducing representation. -/
def kpNormalizedJacquetEquivOfNonzero (B : BlockShape r)
    (A : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (V : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (hA : letI := D.topology; A.obj.IsIrreducible)
    (hV : letI := D.topology; ((kpNormalizedJacquet σ D hn ε B).obj V).obj.IsIrreducible)
    (f : letI := D.topology; V.obj.representation.IntertwiningMap
      ((kpNormalizedInduction σ D hn ε B).obj A).obj.representation)
    (hf : f ≠ 0) :
    letI := D.topology
    ((kpNormalizedJacquet σ D hn ε B).obj V).obj.representation.Equiv A.obj.representation := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let I := BlockShape.leviRootSubsetEquiv r B
  have hI : kpRootShape r I = B := kpRootShape_leviRootSubsetEquiv r B
  let k := kpWholeLeviEquiv σ D
  let j := kpShapeLeviEquiv σ D I hI
  let A' := SmoothRep.pullback j A.obj
  let W := SmoothRep.pullback k V.obj
  let eInd := kpNormalizedInductionShapeIso σ D hn ε I hI A
  let eJac := kpNormalizedJacquetShapeIso σ D hn ε I hI V
  have hA' : A'.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff _ j).mpr hA
  have hW : ((kpLeviJacquet σ D hn (Finset.subset_univ I)).obj W).IsIrreducible :=
    SmoothRep.isIrreducible_of_iso eJac ((isIrreducible_comp_continuousMulEquiv_iff _ j).mpr hV)
  let f' := (SmoothRep.pullbackFunctor k).map (SmoothRep.ofHom f) ≫ eInd.hom
  have hf' : SmoothRep.hom f' ≠ 0 := by
    intro h
    apply hf
    ext v
    apply (SmoothRep.equivOfIso eInd).toLinearEquiv.injective
    change SmoothRep.hom f' v = (SmoothRep.equivOfIso eInd) 0
    rw [h, map_zero]
    rfl
  let eR := kpLeviJacquetEquivOfNonzero σ D hn (Finset.subset_univ I) W A' hW hA'
    (SmoothRep.hom f') hf'
  let J := ((kpNormalizedJacquet σ D hn ε B).obj V).obj
  let e := (SmoothRep.equivOfIso eJac).trans eR
  exact (SmoothRep.equivOfIso (SmoothRep.pullbackSymmIso j J)).symm.trans
    ((Induction.restrictAlongEquiv j.symm.toMonoidHom e).trans
      (SmoothRep.equivOfIso (SmoothRep.pullbackSymmIso j A.obj)))

end Cover

end Langlands.KazhdanPatterson
