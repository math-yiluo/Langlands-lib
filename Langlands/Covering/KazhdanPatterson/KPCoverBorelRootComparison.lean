import Langlands.Covering.KazhdanPatterson.KPCoverBorelRegularity
import Langlands.Global.AdelicEisensteinCuspidalTestStandardizationProof

/-! # Root forms in the rationally conjugated Borel coordinates -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.GeneralLinearStandardFamily
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.KazhdanPatterson

private local instance kpLinearScheme_locallyOfFiniteType (K : Type u) [Field K] (r : ℕ) :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

/-- Each positive diagonal difference has a corresponding root form of the given
presentation that is its positive multiple in the transported Borel coordinates. -/
def KPCoverBorelRootComparisonStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (r : ℕ)
    {P M : GroupScheme (Spec (CommRingCat.of K))} {A : CommGroupScheme (Spec (CommRingCat.of K))}
    {p : P ⟶ kpLinearScheme K r} {l : M ⟶ P} {a : A.toGrp ⟶ M}
    (presentation : ParabolicRootPresentation p l a)
    [Mono presentation.data.i.hom.hom.left] [Fintype (relativeWeylGroup presentation.data.i)]
    [Mono (CommGroupScheme.groupHom presentation.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus presentation.data.T.toGrp),
    let F := family K r
    let B := kpBorelIndex K r
    ∀ (s : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ (kpLinearScheme K r).X)
      (eP : F.P B ≅ P) (κ : F.M B ≅ M),
      eP.hom ≫ p ≫ ((kpLinearScheme K r).innerIso s).hom = F.p B →
      κ.hom ≫ l = F.l B ≫ eP.hom →
      ∀ (i j : Fin r), i < j →
        ∃ β ∈ presentation.unipotentRoots, ∃ d : ℝ, 0 < d ∧ ∀ ν : Fin r → ℂ,
          presentation.rootFunctional hA hT β
            (parameterRestrict eP.inv (kpBorelParameter K r ν)) = (d : ℂ) * (ν i - ν j)

theorem kpCoverBorelRootComparison : KPCoverBorelRootComparisonStatement.{u} := by
  intro K _ _ r P M A p l a presentation _ _ _ hA hT
  dsimp only
  intro s eP κ heP hκ i j hij
  let F := family K r
  let B := kpBorelIndex K r
  let E := (kpLinearScheme K r).innerIso s
  let transported := presentation.compAmbientIso E
  have heP' : eP.inv ≫ F.p B = p ≫ E.hom := by
    rw [← heP, Iso.inv_hom_id_assoc]
  have hrange : SubgroupFunctor.range (F.p B) = SubgroupFunctor.range (p ≫ E.hom) :=
    le_antisymm (SubgroupFunctor.range_le_of_factor eP.hom heP)
      (SubgroupFunctor.range_le_of_factor eP.inv heP')
  have hLevi : κ.hom ≫ l ≫ p ≫ E.hom = F.l B ≫ F.p B := by
    rw [reassoc_of% hκ, heP]
  have hLevi' : κ.inv ≫ F.l B ≫ F.p B = l ≫ p ≫ E.hom := by
    rw [← hLevi, Iso.inv_hom_id_assoc]
  have hMrange : SubgroupFunctor.range (F.l B ≫ F.p B) =
      SubgroupFunctor.range (l ≫ p ≫ E.hom) :=
    le_antisymm (SubgroupFunctor.range_le_of_factor κ.hom hLevi)
      (SubgroupFunctor.range_le_of_factor κ.inv hLevi')
  have : IsIso E.hom.hom.hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).mapIso ((Grp.forget _).mapIso E)).hom)
  have : Mono transported.data.i.hom.hom.left := by
    change Mono (presentation.data.i.hom.hom.left ≫ E.hom.hom.hom.left)
    infer_instance
  have : Mono (CommGroupScheme.groupHom transported.data.f).hom.hom.left :=
    inferInstanceAs (Mono (CommGroupScheme.groupHom presentation.data.f).hom.hom.left)
  let : Fintype (relativeWeylGroup transported.data.i) :=
    @Fintype.ofFinite _ (F.connectedReductive.finite_relativeWeylGroup _
      transported.isCompatible.maximalSplit)
  have : Mono F.i.hom.hom.left := F.maximalSplit.isSplitSubtorus.mono
  have := (F.rootPresentation B).mono_groupHom_f
  let : Fintype (relativeWeylGroup F.i) :=
    @Fintype.ofFinite _ (F.connectedReductive.finite_relativeWeylGroup _ F.maximalSplit)
  let root : {q : Fin r × Fin r // q.1 ≠ q.2} := ⟨(i, j), ne_of_lt hij⟩
  have hroot := (kpBorel_mem_unipotentRoots_iff K r (kpBorelRoot K r root)).mpr ⟨i, j, hij, rfl⟩
  obtain ⟨β, hβ, c, hc, hform⟩ := rootPresentationRootFunctionalComparison
    (F.rootPresentation B) transported
    (F.isCompatible B).splitComponent.isCentralSplitTorus.1.1 F.maximalSplit.isSplitSubtorus.1
    hA hT F.connectedReductive eP.inv heP' hrange hMrange hroot
  refine ⟨β, (presentation.unipotentRoots_compAmbientIso E) ▸ hβ,
    kpBorelRootScale K r root / c, div_pos (kpBorelRootScale_pos K r root) hc, fun ν => ?_⟩
  have h := hform (kpBorelParameter K r ν)
  rw [kpBorel_rootFunctional, presentation.rootFunctional_compAmbientIso E hA hT β] at h
  rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff (Complex.ofReal_ne_zero.mpr hc.ne')]
  rw [mul_comm _ (c : ℂ)]
  exact h.symm

end Langlands.KazhdanPatterson
