import Langlands.Covering.KazhdanPatterson.EqualBlockWeylCosets
import Langlands.Covering.KazhdanPatterson.CoverWholeLeviTransport
import Langlands.Covering.KazhdanPatterson.CoverCuspidalInputStatements
import Langlands.Covering.KazhdanPatterson.KPStandardLeviCuspidality
import Langlands.Representation.Aubert.General.ConjugationComposition
import Langlands.Representation.Aubert.General.RationalRootAssociationCuspidalityTransport
import Langlands.Representation.Filtration.ExactConstituentExtraction
import Langlands.Representation.Classification.SupercuspidalSupport
import Langlands.Representation.Filtration.RepresentationLength

/-! # The equal-block consequence of the covered cuspidal geometric lemma -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory ClosedSemidirect Aubert.General Shahidi
open GeneralLinear (BlockShape blockSum scalar permutation)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open scoped BigOperators

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (r + r) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (hr : 0 < r)

local notation "B" => (twoBlocks r r hr hr)
local notation "w" => (kpSignedBlockWeyl σ hn hr)

/-- The nontrivial Weyl transport of a smooth object on the covered equal-block Levi. -/
def kpEqualBlockWeylConjugate :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    SmoothRep.{0, u, u} ℂ (leviPreimage B σ) ⥤ SmoothRep.{0, u, u} ℂ (leviPreimage B σ) :=
  letI : TopologicalSpace σ.Extension := D.topology
  letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  conjugationFunctor w (Subgroup.mem_normalizer_iff''.mp (kpSignedBlockWeyl_mem_normalizer σ hn hr))

private theorem exists_permutation_lift_same_signedWeyl_coset :
    ∃ (g : σ.Extension), projection σ g = blockWeyl r r F ∧
      g ∈ Subgroup.normalizer (leviPreimage B σ) ∧ g⁻¹ * w ∈ leviPreimage B σ := by
  let s := blockSum (n := r) (m := r) (scalar (n := r) (-1 : Fˣ), 1)
  obtain ⟨k, hk⟩ := projection_surjective σ s
  have hkL : k ∈ leviPreimage B σ := by
    change projection σ k ∈ (B).leviSubgroup F
    rw [hk]
    exact ⟨(twoBlockLeviEquiv hr hr F).symm (scalar (-1 : Fˣ), 1), by rw [twoBlocks_leviEmbedding]; rfl⟩
  let g := k⁻¹ * w
  have hg : projection σ g = blockWeyl r r F := by
    show projection σ (k⁻¹ * w) = _
    rw [map_mul, map_inv, hk, projection_kpSignedBlockWeyl, signedBlockWeyl_eq_sign_mul_blockWeyl]
    exact inv_mul_cancel_left s _
  have hgN : g ∈ Subgroup.normalizer (leviPreimage B σ : Set σ.Extension) := by
    show k⁻¹ * w ∈ Subgroup.normalizer (leviPreimage B σ : Set σ.Extension)
    exact (Subgroup.normalizer (leviPreimage B σ : Set σ.Extension)).mul_mem
      ((leviPreimage B σ).le_normalizer ((leviPreimage B σ).inv_mem hkL))
      (kpSignedBlockWeyl_mem_normalizer σ hn hr)
  refine ⟨g, hg, hgN, ?_⟩
  have he : g⁻¹ * w = w⁻¹ * k * w := by
    show (k⁻¹ * w)⁻¹ * w = _
    group
  rw [he]
  exact (Subgroup.mem_normalizer_iff''.mp (kpSignedBlockWeyl_mem_normalizer σ hn hr) k).mp hkL

/-- Move the length bound and the conjugate subquotient along an equality of block shapes. -/
private theorem jacquet_length_and_subquotient_of_shape_eq (C E : BlockShape (r + r))
    (h : C = E) (g : σ.Extension)
    (hC : ∀ x : σ.Extension, x ∈ leviPreimage C σ ↔ g⁻¹ * x * g ∈ leviPreimage C σ)
    (hE : ∀ x : σ.Extension, x ∈ leviPreimage E σ ↔ g⁻¹ * x * g ∈ leviPreimage E σ) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : LocallyCompactSpace (GeneralLinear (r + r) F) := LocalFieldTopology.generalLinear_locallyCompactSpace F _
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup (GeneralLinear (r + r) F) := LocalFieldTopology.generalLinear_nonarchimedean F _
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    (∀ A : SmoothRep.{0, u, u} ℂ (leviPreimage C σ), A.IsIrreducible →
      IsKPLeviQuasicuspidal σ D hn C A.representation →
      let θ := trivialRadicalCharacter (kpParabolicTriple σ D hn C)
      let J := θ.normalizedLocalizationFunctor.obj (θ.normalizedInductionFunctor.obj A)
      repLength J.representation ≤ 2 ∧ SmoothRep.IsSubquotient ((conjugationFunctor g hC).obj A) J) →
    ∀ A : SmoothRep.{0, u, u} ℂ (leviPreimage E σ), A.IsIrreducible →
      IsKPLeviQuasicuspidal σ D hn E A.representation →
      let θ := trivialRadicalCharacter (kpParabolicTriple σ D hn E)
      let J := θ.normalizedLocalizationFunctor.obj (θ.normalizedInductionFunctor.obj A)
      repLength J.representation ≤ 2 ∧ SmoothRep.IsSubquotient ((conjugationFunctor g hE).obj A) J := by
  subst E
  exact id

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem conjugationFunctor_obj_congr {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {L : Subgroup G} (A : SmoothRep.{0, u, u} ℂ L) {g₁ g₂ : G}
    (h : g₁ = g₂) (h₁ : ∀ x : G, x ∈ L ↔ g₁⁻¹ * x * g₁ ∈ L)
    (h₂ : ∀ x : G, x ∈ L ↔ g₂⁻¹ * x * g₂ ∈ L) :
    (conjugationFunctor g₁ h₁).obj A = (conjugationFunctor g₂ h₂).obj A := by
  subst h
  rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugations by two elements of the same left coset of `L` give isomorphic
transports of a smooth representation of `L`. -/
private def conjugationIsoOfInvMulMem {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {L : Subgroup G} (A : SmoothRep.{0, u, u} ℂ L) (g₁ g₂ : G)
    (h₁ : ∀ x : G, x ∈ L ↔ g₁⁻¹ * x * g₁ ∈ L) (h₂ : ∀ x : G, x ∈ L ↔ g₂⁻¹ * x * g₂ ∈ L)
    (hl : g₁⁻¹ * g₂ ∈ L) :
    (conjugationFunctor g₁ h₁).obj A ≅ (conjugationFunctor g₂ h₂).obj A :=
  let l : L := ⟨g₁⁻¹ * g₂, hl⟩
  have hprod : g₁ * l.val = g₂ := by
    change g₁ * (g₁⁻¹ * g₂) = g₂
    group
  (conjugationFunctor g₁ h₁).mapIso (conjugationFunctorInnerIso l A).symm ≪≫
    conjugationFunctorCompIsoApp l.val g₁ (conjugationMembership_inner l) h₁ A ≪≫
    eqToIso (conjugationFunctor_obj_congr A hprod _ h₂)

include hn in
/-- At most two summands of the geometric filtration are full: the full grades have pairwise
distinct covered Levi cosets, and their normalizing permutation lifts lie in the two cosets of
the covered Levi represented by the identity and the signed swap. -/
private theorem card_full_le_two {m : ℕ} (I : Finset (Fin (r + r - 1)))
    (hL : kpStandardLevi σ I = leviPreimage B σ) (full : Finset (Fin m)) (g : Fin m → σ.Extension)
    (hfull : ∀ j ∈ full, KPWeylAssociate σ I I (g j) ∧
      ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ (g j)⁻¹ * x * g j ∈ kpStandardLevi σ I)
    (huniq : ∀ j ∈ full, ∀ j' ∈ full, (g j)⁻¹ * g j' ∈ kpStandardLevi σ I → j = j') :
    full.card ≤ 2 := by
  classical
  let L := kpStandardLevi σ I
  have hclasses (i : full) : g i.val ∈ L ∨ w⁻¹ * g i.val ∈ L := by
    obtain ⟨hp, hg⟩ := hfull i.val i.property
    have hg' : ∀ x : σ.Extension,
        x ∈ leviPreimage B σ ↔ (g i.val)⁻¹ * x * g i.val ∈ leviPreimage B σ := by
      rw [← hL]
      exact hg
    change g i.val ∈ kpStandardLevi σ I ∨ w⁻¹ * g i.val ∈ kpStandardLevi σ I
    rw [hL]
    exact kpPermutationLift_mem_levi_or_signedWeyl_coset hr σ hn _ hp hg'
  let tag (i : full) : Bool := decide (g i.val ∈ L)
  have htag : Function.Injective tag := by
    intro i j he
    apply Subtype.ext
    apply huniq i.val i.property j.val j.property
    have hiff : g i.val ∈ L ↔ g j.val ∈ L := by
      change decide (g i.val ∈ L) = decide (g j.val ∈ L) at he
      simpa only [decide_eq_decide] using he
    by_cases hi : g i.val ∈ L
    · exact L.mul_mem (L.inv_mem hi) (hiff.mp hi)
    have hwi := (hclasses i).resolve_left hi
    have hwj := (hclasses j).resolve_left (fun hj => hi (hiff.mpr hj))
    have hh := L.mul_mem (L.inv_mem hwi) hwj
    have hh' : (w⁻¹ * g i.val)⁻¹ * (w⁻¹ * g j.val) = (g i.val)⁻¹ * g j.val := by group
    rwa [hh'] at hh
  simpa using Fintype.card_le_of_injective tag htag

/-- The covered geometric lemma bounds the length of the equal-block Jacquet
composite by two, in the whole-cover standard Levi family. -/
private theorem leviJacquet_length_le_two (hgeom : KPLeviCuspidalGeometricLemmaStatement.{u})
    (I : Finset (Fin (r + r - 1))) (hL : kpStandardLevi σ I = leviPreimage B σ) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    ∀ A' : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I), A'.IsIrreducible →
      IsKPStandardCuspidal σ D hn I A' →
      repLength ((kpLeviJacquet σ D hn (Finset.subset_univ I)).obj
        ((kpLeviInduction σ D hn (Finset.subset_univ I)).obj A')).representation ≤ 2 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  classical
  intro A' hA' hQ'
  obtain ⟨m, s, full, g, hfull, hrest, huniq, -⟩ :=
    hgeom F (r + r) n σ D hn I I Finset.univ (Finset.subset_univ _) (Finset.subset_univ _) A' hQ'
  have hcard : full.card ≤ 2 := card_full_le_two σ hn hr I hL full g
    (fun j hj => by
      obtain ⟨_, hp, hg, _⟩ := hfull j hj
      exact ⟨hp, hg⟩) huniq
  have hgrade (i : Fin m) : repLength (s.gradedRepresentation i).ρ =
      if i ∈ full then (1 : ℕ∞) else 0 := by
    by_cases hi : i ∈ full
    · rw [ite_eq_left hi, repLength_eq_one_iff]
      obtain ⟨_, _, hg, ⟨hiso⟩⟩ := hfull i hi
      have hh := (SmoothRep.isIrreducible_pullbackFunctor_obj_iff (conjugationEquiv (g i) hg) A').mpr hA'
      exact SmoothRep.isIrreducible_of_iso hiso.symm hh
    · rw [ite_eq_right hi, repLength_eq_zero_iff]
      rcases hrest i hi with h | ⟨J, hJ, hcard, _⟩
      · exact h
      · exact False.elim ((ne_of_lt (Finset.card_lt_card hJ)) hcard)
  change repLength ((kpLeviJacquet σ D hn (Finset.subset_univ I)).obj
    ((kpLeviInduction σ D hn (Finset.subset_univ I)).obj A')).obj.ρ ≤ 2
  rw [repLength_eq_sum_of_filtration s]
  simp only [hgrade, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_one]
  exact_mod_cast hcard

/-- The covered geometric lemma exhibits the signed Weyl conjugate as a subquotient
of the equal-block Jacquet composite, in the whole-cover standard Levi family. -/
private theorem leviJacquet_weyl_subquotient (hgeom : KPLeviCuspidalGeometricLemmaStatement.{u})
    (I : Finset (Fin (r + r - 1))) (hL : kpStandardLevi σ I = leviPreimage B σ) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    ∀ A' : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I), IsKPStandardCuspidal σ D hn I A' →
      ∀ hw : (∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ w⁻¹ * x * w ∈ kpStandardLevi σ I),
      SmoothRep.IsSubquotient ((conjugationFunctor w hw).obj A')
        ((kpLeviJacquet σ D hn (Finset.subset_univ I)).obj
          ((kpLeviInduction σ D hn (Finset.subset_univ I)).obj A')) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro A' hQ' hw'
  obtain ⟨m, s, full, g, hfull, -, -, hexh⟩ :=
    hgeom F (r + r) n σ D hn I I Finset.univ (Finset.subset_univ _) (Finset.subset_univ _) A' hQ'
  obtain ⟨p, hp, hnP, hpw⟩ := exists_permutation_lift_same_signedWeyl_coset σ hn hr
  rw [← hL] at hnP hpw
  obtain ⟨j, hj, hjp⟩ := hexh p (by rw [kpStandardLevi_univ]; exact Subgroup.mem_top p)
    ⟨blockWeylPermutation r r, hp⟩ (Subgroup.mem_normalizer_iff''.mp hnP)
  obtain ⟨_, _, hjmem, ⟨eg⟩⟩ := hfull j hj
  have hl : (g j)⁻¹ * w ∈ kpStandardLevi σ I := by
    have he : (g j)⁻¹ * w = ((g j)⁻¹ * p) * (p⁻¹ * w) := by group
    rw [he]
    exact (kpStandardLevi σ I).mul_mem hjp hpw
  obtain ⟨S, Q, ⟨eQ⟩⟩ := s.smoothGradedObject_isSubquotient j
  exact ⟨S, Q, ⟨(eg ≪≫ conjugationIsoOfInvMulMem A' (g j) w hjmem hw' hl).symm ≪≫ eQ⟩⟩

/-- The length bound and the Weyl subquotient, moved from the whole-cover standard Levi
family to the normalized parabolic functors of the standard Levi. -/
private theorem standardJacquet_length_and_subquotient
    (hgeom : KPLeviCuspidalGeometricLemmaStatement.{u})
    (I : Finset (Fin (r + r - 1))) (hL : kpStandardLevi σ I = leviPreimage B σ) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : LocallyCompactSpace (GeneralLinear (r + r) F) := LocalFieldTopology.generalLinear_locallyCompactSpace F _
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup (GeneralLinear (r + r) F) := LocalFieldTopology.generalLinear_nonarchimedean F _
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    ∀ A' : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I), A'.IsIrreducible →
      IsKPStandardCuspidal σ D hn I A' →
      ∀ hw : (∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ w⁻¹ * x * w ∈ kpStandardLevi σ I),
      let θ := trivialRadicalCharacter (kpParabolicTriple σ D hn (kpRootShape (r + r) I))
      let J := θ.normalizedLocalizationFunctor.obj (θ.normalizedInductionFunctor.obj A')
      repLength J.representation ≤ 2 ∧ SmoothRep.IsSubquotient ((conjugationFunctor w hw).obj A') J := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (r + r) F) := LocalFieldTopology.generalLinear_locallyCompactSpace F _
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear (r + r) F) := LocalFieldTopology.generalLinear_nonarchimedean F _
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  intro A' hA' hQ' hw' θ J
  obtain ⟨eJ⟩ : Nonempty (J ≅ (kpLeviJacquet σ D hn (Finset.subset_univ I)).obj
      ((kpLeviInduction σ D hn (Finset.subset_univ I)).obj A')) :=
    ⟨kpWholeLeviInductionJacquetIso σ D hn I A'⟩
  exact ⟨(repLength_congr (SmoothRep.equivOfIso eJ)).trans_le
      (leviJacquet_length_le_two σ D hn hr hgeom I hL A' hA' hQ'),
    (leviJacquet_weyl_subquotient σ D hn hr hgeom I hL A' hQ' hw').of_iso_right eJ.symm⟩

/-- The equal-block normalized Jacquet module has length at most two, and contains
its Weyl conjugate datum as a subquotient, by the covered cuspidal geometric lemma. -/
theorem kpEqualBlockCuspidalJacquet_length_and_subquotient
    (hgeom : KPLeviCuspidalGeometricLemmaStatement.{u}) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : LocallyCompactSpace (GeneralLinear (r + r) F) := LocalFieldTopology.generalLinear_locallyCompactSpace F _
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup (GeneralLinear (r + r) F) := LocalFieldTopology.generalLinear_nonarchimedean F _
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    ∀ A : SmoothRep.{0, u, u} ℂ (leviPreimage B σ), A.IsIrreducible →
      IsKPLeviQuasicuspidal σ D hn B A.representation →
      let T := kpParabolicTriple σ D hn B
      let θ := trivialRadicalCharacter T
      let J := θ.normalizedLocalizationFunctor.obj (θ.normalizedInductionFunctor.obj A)
      repLength J.representation ≤ 2 ∧
        SmoothRep.IsSubquotient ((kpEqualBlockWeylConjugate σ D hn hr).obj A) J := by
  intro A hA hQ
  let I := BlockShape.leviRootSubsetEquiv (r + r) B
  have hI : kpRootShape (r + r) I = B := kpRootShape_leviRootSubsetEquiv _ B
  have hL : kpStandardLevi σ I = leviPreimage B σ := congrArg (fun C => leviPreimage C σ) hI
  have hw' : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ w⁻¹ * x * w ∈ kpStandardLevi σ I := by
    rw [hL]
    exact Subgroup.mem_normalizer_iff''.mp (kpSignedBlockWeyl_mem_normalizer σ hn hr)
  exact jacquet_length_and_subquotient_of_shape_eq σ D hn (kpRootShape (r + r) I) B hI w hw'
    (Subgroup.mem_normalizer_iff''.mp (kpSignedBlockWeyl_mem_normalizer σ hn hr))
    (fun A' hA' hQ' => standardJacquet_length_and_subquotient σ D hn hr hgeom I hL A' hA'
      (isKPStandardCuspidal_of_isKPLeviQuasicuspidal σ D hn I A' hQ') hw') A hA hQ

end Langlands.KazhdanPatterson
