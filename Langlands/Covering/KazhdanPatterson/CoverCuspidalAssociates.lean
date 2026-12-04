import Langlands.Covering.KazhdanPatterson.CoverCuspidalEmbedding
import Langlands.Covering.KazhdanPatterson.CoverCuspidalInputStatements
import Langlands.Covering.KazhdanPatterson.CoverLeviFunctorBasics
import Langlands.Representation.Aubert.General.ConjugationComposition
import Langlands.Representation.Filtration.ExactConstituentExtraction
import Langlands.Representation.Filtration.ExactSmoothSubquotients
import Langlands.Representation.Aubert.General.RationalGeometricFiltrationCollapse
import Langlands.Representation.Aubert.General.RationalSupercuspidalInductionExtractionInputsProof

/-! # Associate cuspidal data inside covered standard Levis of `GL_r` -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (projection)
open Aubert.General

attribute [local instance] trivialCoefficientAction

universe u

/-- A subquotient of a representation with a subsingleton carrier has a subsingleton
carrier. -/
theorem subsingleton_of_isSubquotient {H : Type u} [Group H] [TopologicalSpace H]
    {A B : SmoothRep.{0, u, u} ℂ H} (h : SmoothRep.IsSubquotient A B) [Subsingleton B] :
    Subsingleton A := by
  obtain ⟨C, i, q, hi, hq⟩ := SmoothRep.isSubquotient_iff_exists.mp h
  have : Subsingleton C := hi.subsingleton
  exact hq.subsingleton

section Associates

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- Given the parabolic geometry and the geometric lemma, `r^K_L (i^K_I ρ) = 0` for a
cuspidal representation `ρ` of `M̃_I` whenever `|L| < |I|`: no grade of the geometric
filtration survives. -/
theorem subsingleton_kpLeviJacquet_kpLeviInduction_of_card_lt
    (hgeo : KPLeviParabolicGeometryStatement.{u})
    (hgl : KPLeviCuspidalGeometricLemmaStatement.{u})
    {I L K : Finset (Fin (r - 1))} (hIK : I ⊆ K) (hLK : L ⊆ K) (hcard : L.card < I.card) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I), IsKPStandardCuspidal σ D hn I ρ →
      Subsingleton ((kpLeviJacquet.{u, u} σ D hn hLK).obj
        ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro ρ hρ
  obtain ⟨m, s, full, g, hfull, hnon, -, -⟩ := hgl F r n σ D hn I L K hIK hLK ρ hρ
  refine objectRepFiltrationSubsingleton ℂ _ _ m s fun j => ?_
  by_cases hj : j ∈ full
  · obtain ⟨-, hW, hg, -⟩ := hfull j hj
    exact absurd ((hgeo F r n σ D hn).2.2.2 I L (g j) hW hg) hcard.ne
  · rcases hnon j hj with hsub | ⟨J', hJ', hcardJ', -⟩
    · exact hsub
    · have := Finset.card_lt_card hJ'
      omega

/-- Given the geometric lemma, a representation `ρ'` of `M̃_{I'}` isomorphic to the
conjugate `ᵍρ` of a cuspidal representation `ρ` of `M̃_I`, by a lift `g ∈ M̃_K` of a
permutation matrix with `M̃_{I'} = g M̃_I g⁻¹`, is a subquotient of `r^K_{I'} (i^K_I ρ)`. -/
theorem isSubquotient_kpLeviJacquet_kpLeviInduction_of_conjugate
    (hgl : KPLeviCuspidalGeometricLemmaStatement.{u})
    {I I' K : Finset (Fin (r - 1))} (hIK : I ⊆ K) (hI'K : I' ⊆ K) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    ∀ (ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
      (ρ' : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I')),
      IsKPStandardCuspidal σ D hn I ρ →
      ∀ g ∈ kpStandardLevi σ K, KPWeylAssociate σ I I' g →
      ∀ hg : (∀ x : σ.Extension,
          x ∈ kpStandardLevi σ I' ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I),
        Nonempty (ρ' ≅ (conjugationFunctor g hg).obj ρ) →
        SmoothRep.IsSubquotient ρ' ((kpLeviJacquet.{u, u} σ D hn hI'K).obj
          ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro ρ ρ' hρ g hgK hW hg ⟨e⟩
  obtain ⟨m, s, full, gs, hfull, -, -, hsurj⟩ := hgl F r n σ D hn I I' K hIK hI'K ρ hρ
  obtain ⟨j, hj, hjg⟩ := hsurj g hgK hW hg
  obtain ⟨-, -, hgj, ⟨ej⟩⟩ := hfull j hj
  exact SmoothRep.IsSubquotient.of_iso_left
    (ej ≪≫ (conjugationFunctorObjIsoOfInvMulMem hgj hg hjg ρ).symm ≪≫ e.symm)
    (ObjectRepFiltration.smoothGradedObject_isSubquotient s j)

/-- Given the parabolic geometry, transitivity of Jacquet restriction and the geometric lemma,
conjugates of cuspidal representations by lifts of permutation matrices in `M̃_K` are
cuspidal. -/
theorem IsKPStandardCuspidal.of_conjugate
    (hgeo : KPLeviParabolicGeometryStatement.{u}) (hst : KPLeviParabolicStagesStatement.{u})
    (hgl : KPLeviCuspidalGeometricLemmaStatement.{u})
    {I I' K : Finset (Fin (r - 1))} (hIK : I ⊆ K) (hI'K : I' ⊆ K) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    ∀ (ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
      (ρ' : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I')),
      IsKPStandardCuspidal σ D hn I ρ →
      ∀ g ∈ kpStandardLevi σ K, KPWeylAssociate σ I I' g →
      ∀ hg : (∀ x : σ.Extension,
          x ∈ kpStandardLevi σ I' ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I),
        Nonempty (ρ' ≅ (conjugationFunctor g hg).obj ρ) →
        IsKPStandardCuspidal σ D hn I' ρ' := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro ρ ρ' hρ g hgK hW hg hiso L hLI'
  have hcard : I'.card = I.card := (hgeo F r n σ D hn).2.2.2 I I' g hW hg
  have hsub := isSubquotient_kpLeviJacquet_kpLeviInduction_of_conjugate σ D hn hgl hIK hI'K
    ρ ρ' hρ g hgK hW hg hiso
  have hex := kpLeviJacquet_mapsShortExactIntertwiners σ D hn hLI'.subset
    ((hgeo F r n σ D hn).2.1 L I' hLI'.subset)
  have hsub' := ExactSmoothTransport.map_isSubquotient _ hex hsub
  obtain ⟨e⟩ := (hst F r n σ D hn).1 L I' K hLI'.subset hI'K
  have hLcard := Finset.card_lt_card hLI'
  have hzero := subsingleton_kpLeviJacquet_kpLeviInduction_of_card_lt σ D hn hgeo hgl hIK
    (hLI'.subset.trans hI'K) (by omega) ρ hρ
  have : Subsingleton ((kpLeviJacquet.{u, u} σ D hn hLI'.subset).obj
      ((kpLeviJacquet.{u, u} σ D hn hI'K).obj ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ))) :=
    subsingleton_of_iso (e.app _)
  exact subsingleton_of_isSubquotient hsub'

/-- Given the geometric lemma, `r^K_{I'} (i^K_I ρ)` has finite length for an irreducible
cuspidal representation `ρ` of `M̃_I` when `|I'| = |I|`: each grade of the geometric
filtration is zero or a conjugate of `ρ`. -/
theorem kpLeviJacquet_kpLeviInduction_hasFiniteLength_of_card_eq
    (hgl : KPLeviCuspidalGeometricLemmaStatement.{u})
    {I I' K : Finset (Fin (r - 1))} (hIK : I ⊆ K) (hI'K : I' ⊆ K) (hcard : I'.card = I.card) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I), ρ.IsIrreducible →
      IsKPStandardCuspidal σ D hn I ρ →
      ((kpLeviJacquet.{u, u} σ D hn hI'K).obj
        ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ)).HasFiniteLength := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro ρ hirr hρ
  obtain ⟨m, s, full, g, hfull, hnon, -, -⟩ := hgl F r n σ D hn I I' K hIK hI'K ρ hρ
  refine RationalPointFamily.smooth_hasFiniteLength_of_filtration_grades_le_one s fun j => ?_
  by_cases hj : j ∈ full
  · obtain ⟨-, -, hg, ⟨e⟩⟩ := hfull j hj
    exact RationalPointFamily.repLength_le_one_of_iso_conjugation (g j) hg hirr e
  · rcases hnon j hj with hsub | ⟨J', hJ', hcardJ', -⟩
    · have : repLength (s.gradedRepresentation j).ρ = 0 := repLength_eq_zero_iff.mpr hsub
      rw [this]
      exact zero_le
    · have := Finset.card_lt_card hJ'
      omega

/-- Given the parabolic geometry, first adjointness inside covered standard Levis turns a
surjection `r^K_I A → B` onto a nonzero representation `B` into a nonzero intertwiner
`A → i^K_I B`. -/
theorem exists_kpLeviInduction_hom_ne_zero_of_surjective
    (hgeo : KPLeviParabolicGeometryStatement.{u}) {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ (A : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K))
      (B : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)), Nontrivial B →
      ∀ q : (kpLeviJacquet.{u, u} σ D hn hIK).obj A ⟶ B,
      Function.Surjective (SmoothRep.hom q) →
      ∃ (f : A ⟶ (kpLeviInduction.{u, u} σ D hn hIK).obj B) (x : A),
        SmoothRep.hom f x ≠ 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let := (kpStandardLevi_isClosed σ D hn K).locallyCompactSpace
  intro A B hB q hq
  let h := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK
  let hU := (kpStandardUnipotent_isClosed σ D hn I).preimage
    (continuous_subtype_val : Continuous fun x : kpStandardLevi σ K => (x : σ.Extension))
  have hδ : IsUnimodularModulus _ hU :=
    isUnimodularModulus_of_isLimitOfCompactSubgroups _ hU ((hgeo F r n σ D hn).2.1 I K hIK)
  let e := subgroupOfContinuousEquiv (kpStandardLevi_mono σ hIK)
  let q' : (jacquetFunctor h hU).obj A ⟶ (SmoothRep.pullbackFunctor e).obj B :=
    CuspidalEmbedding.roundTripPullbackMap e (𝟙 _) ≫ (SmoothRep.pullbackFunctor e).map q
  refine ⟨CuspidalEmbedding.adjointOfJacquetMap.{u, u} h hU hδ A _ q', ?_⟩
  by_contra hall
  push Not at hall
  have hzero : SmoothRep.hom (CuspidalEmbedding.adjointOfJacquetMap.{u, u} h hU hδ A _ q') =
      0 := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    exact hall x
  have hq0 : SmoothRep.hom q' = 0 := by
    have heq := congrArg (FirstAdjointness.equiv h hU hδ A _) hzero
    simpa only [CuspidalEmbedding.adjointOfJacquetMap, SmoothRep.hom_ofHom,
      LinearEquiv.apply_symm_apply, map_zero] using heq
  obtain ⟨b, hb⟩ := exists_ne (0 : B)
  obtain ⟨a, ha⟩ := hq b
  apply hb
  rw [← ha]
  have h1 : SmoothRep.hom q' a = 0 := by
    rw [hq0]
    rfl
  exact h1

end Associates

/-- Bernstein–Zelevinsky 2.9, (i) ⇒ (ii), inside covered standard Levis, from the parabolic
geometry, transitivity of Jacquet restriction, the geometric lemma and the cuspidal splitting:
if `(I, ρ)` is a cuspidal datum in `M̃_K` and `ρ' ≅ ᵍρ` for a lift `g ∈ M̃_K` of a
permutation matrix with `M̃_{I'} = g M̃_I g⁻¹`, there is a nonzero intertwiner
`i^K_I ρ → i^K_{I'} ρ'`. -/
theorem kpLeviInduction_exists_hom_ne_zero_of_conjugate
    (hgeo : KPLeviParabolicGeometryStatement.{u}) (hst : KPLeviParabolicStagesStatement.{u})
    (hgl : KPLeviCuspidalGeometricLemmaStatement.{u})
    (hsplit : KPLeviCuspidalSplittingStatement.{u})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    ∀ (K I I' : Finset (Fin (r - 1))) (hIK : I ⊆ K) (hI'K : I' ⊆ K)
      (ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
      (ρ' : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I')),
      ρ.IsIrreducible → IsKPStandardCuspidal σ D hn I ρ →
      ∀ g ∈ kpStandardLevi σ K, KPWeylAssociate σ I I' g →
      ∀ hg : (∀ x : σ.Extension,
          x ∈ kpStandardLevi σ I' ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I),
        Nonempty (ρ' ≅ (conjugationFunctor g hg).obj ρ) →
        ∃ (f : (kpLeviInduction.{u, u} σ D hn hIK).obj ρ ⟶
            (kpLeviInduction.{u, u} σ D hn hI'K).obj ρ')
          (x : (kpLeviInduction.{u, u} σ D hn hIK).obj ρ), SmoothRep.hom f x ≠ 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro K I I' hIK hI'K ρ ρ' hirr hρ g hgK hW hg hiso
  obtain ⟨e⟩ := hiso
  have hcard : I'.card = I.card := (hgeo F r n σ D hn).2.2.2 I I' g hW hg
  have hirr' : ρ'.IsIrreducible :=
    smooth_isIrreducible_of_iso_pullback (conjugationEquiv g hg) ρ ρ' e hirr
  have hcusp' := IsKPStandardCuspidal.of_conjugate σ D hn hgeo hst hgl hIK hI'K ρ ρ' hρ g hgK
    hW hg ⟨e⟩
  have hsub := isSubquotient_kpLeviJacquet_kpLeviInduction_of_conjugate σ D hn hgl hIK hI'K
    ρ ρ' hρ g hgK hW hg ⟨e⟩
  have hfin := kpLeviJacquet_kpLeviInduction_hasFiniteLength_of_card_eq σ D hn hgl hIK hI'K
    hcard ρ hirr hρ
  obtain ⟨q, hq⟩ := (hsplit F r n σ D hn).2 I' _ ρ' hfin hirr' hcusp' hsub
  have : ρ'.representation.IsIrreducible := hirr'
  have hnt : Nontrivial ρ' :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (kpStandardLevi σ I')) ρ'.representation.asModule
  exact exists_kpLeviInduction_hom_ne_zero_of_surjective σ D hn hgeo hI'K _ ρ' hnt q hq

end Langlands.KazhdanPatterson
