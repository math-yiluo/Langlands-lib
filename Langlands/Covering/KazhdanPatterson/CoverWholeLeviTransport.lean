import Langlands.Covering.KazhdanPatterson.CoverParabolicFunctorComparison
import Langlands.Covering.KazhdanPatterson.CoverNormalizedInductionUnitarity
import Langlands.Representation.Aubert.General.GroupTransport
import Langlands.Representation.Induction.ClosedSemidirectDecomposition

/-! # Transport of the covered induction and Jacquet composite to the whole Levi -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory ClosedSemidirect
open Aubert.General
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- Normalized induction followed by normalized Jacquet restriction in the
literal whole cover agrees with the same composite in its full-root Levi. -/
def kpWholeLeviInductionJacquetIso (I : Finset (Fin (r - 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    ∀ A : SmoothRep.{0, u, v} ℂ (kpStandardLevi σ I),
      let T := kpParabolicTriple σ D hn (kpRootShape r I)
      let θ := trivialRadicalCharacter T
      θ.normalizedLocalizationFunctor.obj (θ.normalizedInductionFunctor.obj A) ≅
        (kpLeviJacquet σ D hn (Finset.subset_univ I)).obj
          ((kpLeviInduction σ D hn (Finset.subset_univ I)).obj A) := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  letI : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  letI : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  intro A
  let T := kpParabolicTriple σ D hn (kpRootShape r I)
  let θ := trivialRadicalCharacter T
  let K := kpStandardLevi σ Finset.univ
  letI : LocallyCompactSpace K := (kpStandardLevi_isClosed σ D hn Finset.univ).locallyCompactSpace
  letI : NonarchimedeanGroup K := subgroupNonarchimedean _
  let e := kpWholeLeviEquiv σ D
  let h := T.isSemidirectDecomposition
  let h' := kpStandard_isSemidirectDecomposition_of_subset σ D hn (Finset.subset_univ I)
  let P' := (kpStandardParabolic σ I).subgroupOf K
  let M' := (kpStandardLevi σ I).subgroupOf K
  let U' := (kpStandardUnipotent σ D hn I).subgroupOf K
  have hP (x : K) : x ∈ P' ↔ e x ∈ T.P := Iff.rfl
  have hM (x : K) : x ∈ M' ↔ e x ∈ T.M := Iff.rfl
  have hU (x : K) : x ∈ U' ↔ e x ∈ T.U := Iff.rfl
  have hU' : IsClosed (U' : Set K) := T.closed_U.preimage continuous_subtype_val
  let m := GroupTransport.subgroupEquiv e hM
  let F := (normalizedInductionFunctor h T.closed_U).obj A
  let J := (jacquetFunctor h T.closed_U).obj F
  have hδ := isUnimodularModulus_of_isLimitOfCompactSubgroups T.U T.closed_U
    (isLimitOfCompactSubgroups_kpRadical σ D hn (kpRootShape r I))
  let e₁ := θ.normalizedLocalizationFunctor.mapIso (θ.normalizedInductionIso h rfl hδ A)
  let Back := SmoothRep.pullbackFunctor m.symm
  let e₂ : J ≅ Back.obj ((SmoothRep.pullbackFunctor m).obj J) :=
    SmoothRep.mkIso (equivOfRepresentationEq (by
      apply MonoidHom.ext
      intro a
      change J.representation a = J.representation (m (m.symm a))
      rw [m.apply_symm_apply]))
  let e₃ := Back.mapIso (GroupTransport.jacquetIsoApp h h' e hM hU T.closed_U hU' F)
  let e₄ := Back.mapIso ((jacquetFunctor h' hU').mapIso
    (GroupTransport.inductionIsoApp h h' e hP hM hU T.closed_U hU' A))
  refine e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ ?_
  exact e₄

end Langlands.KazhdanPatterson
