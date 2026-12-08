import Langlands.Covering.KazhdanPatterson.KPJacquetInductionCount
import Langlands.Covering.KazhdanPatterson.KPRootDataSupportMatrix
import Langlands.Covering.KazhdanPatterson.RefinedCoverLeviFunctorIsos
import Langlands.Representation.Parabolic.FlattenedTensorOccurrences

/-! # A geometric Jacquet piece on specified block refinements -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General Geometric
open GeneralLinear (BlockShape permutation)
open NormalizedTwoCocycle.Extension (projection)

universe u

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- Take the relative Jacquet module on the source refinement, conjugate it by
the lift, and induce to the coarse target Levi. -/
def kpRefinementGeometricPiece (B C : BlockShape r)
    (S : BlockRefinement B) (T : BlockRefinement C) (g : σ.Extension)
    (hg : ∀ x : σ.Extension, x ∈ leviPreimage (C.flatten T) σ ↔
      g⁻¹ * x * g ∈ leviPreimage (B.flatten S) σ)
    (ρ : letI := D.topology; SmoothRep.{0, u, u} ℂ (leviPreimage B σ)) :
    letI := D.topology
    SmoothRep.{0, u, u} ℂ (leviPreimage C σ) :=
  letI := D.topology
  (refinedCoveredInductionFunctor.{u, u} C T σ D hn).obj
    ((conjugationFunctor g hg).obj ((refinedCoveredFineJacquetFunctor.{u, u} B S σ D hn).obj ρ))

private theorem exists_kpLeviGeometricPiece_isSubquotient
    {I J K : Finset (Fin (r - 1))} (hI : I ⊆ K) (hJ : J ⊆ K)
    (w : KPLeviMinimalReps I J K)
    (ρ : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)) :
    let Iw := vanishingRoots I J w.val
    let Jw := conjugateRoots Iw w.val
    letI := D.topology
    ∃ (g : σ.Extension), projection σ g = permutation r F w.val ∧
      ∃ (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ Jw ↔
          g⁻¹ * x * g ∈ kpStandardLevi σ Iw),
        ((kpLeviInduction.{u, u} σ D hn conjugateRoots_vanishingRoots_subset).obj
          ((conjugationFunctor g hg).obj
            ((kpLeviJacquet.{u, u} σ D hn vanishingRoots_subset).obj ρ))).IsSubquotient
          ((kpLeviJacquet.{u, u} σ D hn hJ).obj ((kpLeviInduction.{u, u} σ D hn hI).obj ρ)) := by
  let : TopologicalSpace σ.Extension := D.topology
  intro Iw Jw
  obtain ⟨m, s, e, hs⟩ := kpLeviGeometricLemma F r n σ D hn I J K hI hJ ρ
  let j := e.symm w
  have he : (e j).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
  obtain ⟨A, L, _, _, g, _, hgP, hA, hg, ⟨eg⟩⟩ := hs j
  have hgw : projection σ g = permutation r F w.val :=
    hgP.trans (congrArg (permutation r F) he)
  have hAIw : A = Iw := eq_of_forall_mem_kpStandardLevi_iff σ fun x =>
    (hA x).trans (by
      symm
      simpa only [Iw, mem_kpStandardLevi, map_mul, map_inv, hgw] using
        mem_vanishingRoots_levi_iff w.property.1 (projection σ x))
  subst A
  have hLJw : L = Jw := eq_of_forall_mem_kpStandardLevi_iff σ fun x =>
    (hg x).trans (mem_kpStandardLevi_conjugateRoots_iff σ
      (isMinimalRepresentative_vanishingRoots w.property.1) blocksInto_vanishingRoots hgw x).symm
  subst L
  exact ⟨g, hgw, hg, SmoothRep.IsSubquotient.of_iso_left eg
    (s.smoothGradedObject_isSubquotient j)⟩

set_option maxHeartbeats 1600000 in
/-- The piece for a prescribed minimal representative is an actual Jacquet
subquotient when the source and target refinements have the intersection roots. -/
theorem exists_kpRefinementGeometricPiece_isSubquotient
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (B C : BlockShape r) (S : BlockRefinement B) (T : BlockRefinement C)
    (w : Equiv.Perm (Fin r)) (hw : IsMinimalRepresentative B C w)
    (hS : kpRootShape r (vanishingRoots (BlockShape.leviRootSubsetEquiv r B)
      (BlockShape.leviRootSubsetEquiv r C) w) = B.flatten S)
    (hT : kpRootShape r (conjugateRoots (vanishingRoots (BlockShape.leviRootSubsetEquiv r B)
      (BlockShape.leviRootSubsetEquiv r C) w) w) = C.flatten T)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B) :
    let J := BlockShape.leviRootSubsetEquiv r C
    let hC := kpRootShape_leviRootSubsetEquiv r C
    letI := D.topology
    ∃ (g : σ.Extension), projection σ g = permutation r F w ∧
      ∃ (hg : ∀ x : σ.Extension, x ∈ leviPreimage (C.flatten T) σ ↔
          g⁻¹ * x * g ∈ leviPreimage (B.flatten S) σ),
        (SmoothRep.pullback (kpShapeLeviEquiv σ D J hC)
          (kpRefinementGeometricPiece σ D hn B C S T g hg τ.obj)).IsSubquotient
          ((kpLeviJacquet.{u, u} σ D hn (Finset.subset_univ J)).obj
            (SmoothRep.pullback (kpWholeLeviEquiv σ D) ((kpNormalizedInduction σ D hn ε B).obj τ).obj)) := by
  intro J hC
  let : TopologicalSpace σ.Extension := D.topology
  let I := BlockShape.leviRootSubsetEquiv r B
  let A := vanishingRoots I J w
  let L := conjugateRoots A w
  have hB := kpRootShape_leviRootSubsetEquiv r B
  have hw' : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w := by
    simpa only [I, J, kpRootShape_leviRootSubsetEquiv] using hw
  have hwK : w ∈ blockWeyl (kpRootShape r Finset.univ) := by
    apply (CuspidalSupport.permutation_mem_levi_iff (R := F) _ w).mp
    rw [← projection_kpPermutationLift σ w, ← mem_kpStandardLevi, kpStandardLevi_univ]
    exact Subgroup.mem_top _
  let v : KPLeviMinimalReps I J Finset.univ := ⟨w, hw', hwK⟩
  let ρ := SmoothRep.pullback (kpShapeLeviEquiv σ D I hB) τ.obj
  obtain ⟨g, hgw, hg, hsq⟩ := exists_kpLeviGeometricPiece_isSubquotient σ D hn
    (Finset.subset_univ I) (Finset.subset_univ J) v ρ
  have hg' (x : σ.Extension) :
      x ∈ leviPreimage (C.flatten T) σ ↔ g⁻¹ * x * g ∈ leviPreimage (B.flatten S) σ := by
    rw [← hT, ← hS]
    exact hg x
  let eA := kpShapeLeviEquiv σ D A hS
  let eL := kpShapeLeviEquiv σ D L hT
  let X := (refinedCoveredFineJacquetFunctor.{u, u} B S σ D hn).obj τ.obj
  let Y := (kpLeviJacquet.{u, u} σ D hn (vanishingRoots_subset (I := I) (J := J) (w := w))).obj ρ
  let ej := refinedCoveredFineJacquetKPLeviIso σ D hn B S vanishingRoots_subset hS hB τ.obj
  let ec : (conjugationFunctor g hg').obj X ≅
      SmoothRep.pullback eL.symm ((conjugationFunctor g hg).obj Y) :=
    (conjugationFunctor g hg').mapIso (SmoothRep.pullbackSymmIso eA X).symm ≪≫
      (conjugationFunctor g hg').mapIso ((SmoothRep.pullbackFunctor eA.symm).mapIso ej) ≪≫
      conjugationPullbackShapeIso σ D hS hT g hg hg' Y
  let ei := refinedCoveredInductionKPLeviIso σ D hn C T conjugateRoots_vanishingRoots_subset
    hT hC ((conjugationFunctor g hg').obj X)
  let ec' : SmoothRep.pullback eL ((conjugationFunctor g hg').obj X) ≅
      (conjugationFunctor g hg).obj Y :=
    (SmoothRep.pullbackFunctor eL).mapIso ec ≪≫ SmoothRep.pullbackSymmIso eL.symm _
  let ep := ei ≪≫ (kpLeviInduction.{u, u} σ D hn conjugateRoots_vanishingRoots_subset).mapIso ec'
  let ea := (kpLeviJacquet.{u, u} σ D hn (Finset.subset_univ J)).mapIso
    (kpNormalizedInductionShapeIso σ D hn ε I hB τ).symm
  exact ⟨g, hgw, hg', (SmoothRep.IsSubquotient.of_iso_left ep.symm hsq).of_iso_right ea⟩

end Langlands.KazhdanPatterson
