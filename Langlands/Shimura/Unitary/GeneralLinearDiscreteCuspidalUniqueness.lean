import Langlands.Shimura.Unitary.GeneralLinearDiscreteCuspidalSupportComparison
import Langlands.Automorphic.GeneralLinearCanonicalCuspidalSummandRealizationProof
import Langlands.Automorphic.GeneralLinearCanonicalSummandRealizationProof
import Langlands.Automorphic.GeneralLinearClosedSubspaceForms
import Langlands.Automorphic.CuspidalOperatorMultiplicityOneProof
import Langlands.Global.Factors.CuspidalIsobaricSingleBlock
import Langlands.Global.Factors.CuspidalIsobaricSupportProof
import Langlands.Global.Factors.CuspidalSupportEveryPlaceProof
import Langlands.Global.Factors.CuspidalSupportSeveralBlocks
import Langlands.Global.Factors.CuspidalSupportUniquenessProof
import Langlands.Global.AdeleQuotientCompactProof

/-! # Uniqueness of a discrete general linear summand with cuspidal support of one block -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj BigOperators
open Langlands.Global Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Automorphic.GroupSchemeFunctions
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)

namespace Langlands.Shimura.HarrisClozel

attribute [local instance] discreteHeckeGeneralLinearIsAffine
  discreteHeckeGeneralLinearLocallyOfFiniteType discreteHeckeLocalTopology
  discreteHeckeRationalAddCommGroup discreteHeckeContinuousAddCommGroup
  discreteHeckeSmoothAddCommGroup discreteHeckeFormsAddCommGroup
  discreteHeckeStableAddCommGroup discreteHeckeRealizationAddCommGroup

variable (F : Type) [Field F] [NumberField F] (r : ℕ)

local notation "n" => r + 1
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "hG" => isConnectedReductive_generalLinear F (Fin n)
local notation "π" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)
local notation "Cusp" =>
  canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter parabolicDynamic hG

variable [CompactSpace (AdeleQuotient F)]

set_option maxHeartbeats 1500000 in
private theorem cuspidal_has_singleton_support (S : CuspidalOperatorRealization F r) :
    S.toIrreducibleSubquotient.HasCuspidalSupport.{0, 0}
      ({PositiveRankCuspidalClass.ofFixedRank S.isoClass} : IsobaricData F) := by
  obtain ⟨A, hAI, hAA⟩ := cuspidalIrreducibleAdmissibleFiniteSliceExistence F r S
  obtain ⟨P, hP⟩ := S.exists_presentation_of_finiteSlice A hAI hAA
  let family : Fin 1 → CuspidalOperatorRealization F r := fun _ => S
  let presentations : ∀ i, CuspidalSpectralPresentation.{0, 0} (family i) := fun _ => P
  have ha (i : Fin 1) : HasIrreducibleAdmissibleComponents (presentations i) := hP
  have hrank : ∑ _i : Fin 1, (r + 1) = r + 1 := Fin.sum_univ_one _
  refine ⟨1, fun _ => r, hrank, family, presentations, ha, ?_, ?_⟩
  · exact cuspidalIsobaricSupport F r 1 (fun _ => r) hrank family presentations ha
      S.toIrreducibleSubquotient (singleCuspidalBlock_isobaric S presentations ha)
  · change Finset.univ.val.map
      (fun _ : Fin 1 => PositiveRankCuspidalClass.ofFixedRank S.isoClass) = _
    rw [Finset.univ_unique, Finset.singleton_val, Multiset.map_singleton]

set_option maxHeartbeats 1600000 in
private theorem realize_cuspidal_summand (T : Subrepresentation π)
    (hT : IsClosedIrreducible T) (hCuspidal : T.toSubmodule ≤ Cusp) :
    ∃ (S : CuspidalOperatorRealization F r) (J : S.toIrreducibleSubquotient.Space →ₗ[ℂ] H),
      IsCanonicalL2SummandRealization T.toSubmodule S.toIrreducibleSubquotient J ∧
      T.toSubmodule = cuspidalRealizationClosure F r S := by
  obtain ⟨S, j, hj, hclass, hclosure, hloc⟩ :=
    generalLinearCanonicalCuspidalSummandRealization F r T.toSubmodule
      hT.isIrreducibleSubrepresentation hCuspidal
  let e := S.toIrreducibleSubquotientEquiv
  let J := j.comp e.symm.toLinearEquiv.toLinearMap
  have hJE (f : S.Space) : J (e f) = j f := congrArg j (e.symm_apply_apply f)
  have hRange : LinearMap.range J = LinearMap.range j := by
    ext φ
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e.symm x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e x, hJE x⟩
  refine ⟨S, J, ⟨rfl, hj.comp e.symm.injective, ?_, hRange ▸ hclosure, ?_⟩, ?_⟩
  · intro f
    have h : J (S.toIrreducibleSubquotient.subquotient.projection f) = j f := hJE f
    rw [h]
    exact hclass f
  · intro p g x
    let b := S.realization.toSubquotientFiniteEquiv
    have hb := Representation.IntertwiningMap.isIntertwining _ _ b.symm.toIntertwiningMap
      (FiniteAdelicGL.localInclusion F n p g) x
    exact (congrArg j hb).trans (hloc p g (e.symm x))
  · have hclasses :
        {φ | ∃ f : S.Space,
          IsCanonicalGeneralLinearFormClass F r φ (S.realization.toContinuous f)} =
          (LinearMap.range j : Set H) := by
      ext φ
      constructor
      · rintro ⟨f, hf⟩
        exact ⟨f, (canonicalL2Equiv F G).symm.injective
          (IsGeneralLinearFormClass.unique (hclass f) hf)⟩
      · rintro ⟨f, rfl⟩
        exact ⟨f, hclass f⟩
    rw [cuspidalRealizationClosure, hclasses, Submodule.span_eq, hclosure]

set_option maxHeartbeats 1800000 in
private theorem cuspidal_projection_eq_zero_of_not_le_cusp
    (T : Subrepresentation π) (hT : IsClosedIrreducible T)
    (hNoncuspidal : ¬ T.toSubmodule ≤ Cusp)
    {Q : IrreducibleOperatorSubquotient F r} {j : Q.Space →ₗ[ℂ] H}
    (hj : IsCanonicalL2SummandRealization T.toSubmodule Q j)
    (f : Q.subquotient.upper.Space)
    (hf : IsCuspidal F n (Q.subquotient.upper.toContinuous f)) :
    Q.subquotient.projection f = 0 := by
  let U := T.toSubmodule ⊓ Cusp
  have hUclosed : IsClosed (U : Set H) := hT.2.1.inter
    (isClosed_canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter parabolicDynamic hG)
  have hUinv (a : AdelicGroupPoints F G) (x : H) (hx : x ∈ U) : π a x ∈ U :=
    ⟨T.apply_mem_toSubmodule a hx.1,
      (canonicalFullAEL2CuspidalSubrepresentation F G centralSplitTorusCharacter parabolicDynamic
        hG).apply_mem_toSubmodule a hx.2⟩
  have hU : U = ⊥ :=
    (hT.isIrreducibleSubrepresentation.2.2.2 U inf_le_left hUclosed hUinv).resolve_right
      (fun he => hNoncuspidal (he ▸ inf_le_right))
  have hP : j (Q.subquotient.projection f) ∈ T.toSubmodule := by
    rw [← hj.2.2.2.1]
    exact (LinearMap.range j).le_topologicalClosure ⟨_, rfl⟩
  have hC : j (Q.subquotient.projection f) ∈ Cusp := by
    let hs := isSplitComponent_canonicalComponent F G
    let hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
    let := canonical_finiteIndex F G hG
    obtain ⟨I, hI, ⟨e⟩⟩ := hs.isCentralSplitTorus.isSplitSubtorus.1
    let := Fintype.ofFinite I
    rw [mem_canonicalFullAEL2CuspidalSubmodule_iff]
    exact mem_fullAEL2CuspidalSubmodule_of_isCuspidal F r (canonicalTorus F G)
      (canonicalComponent F G) hi I e hs.1.2 parabolicDynamic (hj.2.2.1 f) hf
  have hx : j (Q.subquotient.projection f) ∈ U := ⟨hP, hC⟩
  rw [hU, Submodule.mem_bot] at hx
  exact hj.2.1 (hx.trans (map_zero j).symm)

set_option maxHeartbeats 1700000 in
private theorem card_support_gt_one_of_not_le_cusp
    (T : Subrepresentation π) (hT : IsClosedIrreducible T)
    (hNoncuspidal : ¬ T.toSubmodule ≤ Cusp)
    {Q : IrreducibleOperatorSubquotient F r} {j : Q.Space →ₗ[ℂ] H}
    (hj : IsCanonicalL2SummandRealization T.toSubmodule Q j)
    {D : IsobaricData F} (hD : Q.HasCuspidalSupport.{0, 0} D) :
    1 < D.card := by
  obtain ⟨k, m, hm, S, P, h, hQ, rfl⟩ := hD
  obtain ⟨k', m', hm', S', P', h', hk', hQ'⟩ :=
    cuspidalSupportExistence_of_cuspidal_projection_eq_zero F r Q
      (cuspidal_projection_eq_zero_of_not_le_cusp F r T hT hNoncuspidal hj)
  obtain ⟨e, _⟩ := cuspidalSupportUniqueness.{0, 0} F r k' k m' m hm' hm S' S P' P
    h' h Q hQ' hQ.1
  have hk : k' = k := by simpa using Fintype.card_congr e
  let classes (i : Fin k) : PositiveRankCuspidalClass F := ⟨m i, (S i).isoClass⟩
  change 1 < (Finset.univ.val.map classes).card
  rwa [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, ← hk]

omit [CompactSpace (AdeleQuotient F)] in
/-- Two closed irreducible canonical summands with matching finite constituents outside a
finite set coincide if the first is contained in the cuspidal subspace. -/
def GeneralLinearDiscreteCuspidalUniquenessStatement : Prop :=
  ∀ (T T' : Subrepresentation π) (_ : IsClosedIrreducible T) (_ : IsClosedIrreducible T')
    (_ : T.toSubmodule ≤ Cusp) (bad : Finset (Langlands.Global.FinitePlace F)),
    (∀ p : Langlands.Global.FinitePlace F, p ∉ bad →
      ∃ (X X' : ModuleCat.{0} ℂ)
        (τ : Representation ℂ (PlaceGroupPoints F G (.inr p)) X)
        (τ' : Representation ℂ (PlaceGroupPoints F G (.inr p)) X'),
        IsFiniteConstituent T.toRepresentation p X τ ∧
        IsFiniteConstituent T'.toRepresentation p X' τ' ∧ Nonempty (τ.Equiv τ')) → T = T'

omit [CompactSpace (AdeleQuotient F)] in
set_option maxHeartbeats 1800000 in
/-- Equality of supports forces the second summand to be cuspidal and identifies its
cuspidal realization with that of the first summand. -/
theorem generalLinearDiscreteCuspidalUniqueness :
    GeneralLinearDiscreteCuspidalUniquenessStatement F r := by
  intro T T' hT hT' hC bad hmatch
  let := compactSpace_adeleQuotient F
  obtain ⟨S, j, hj, hClosure⟩ := realize_cuspidal_summand F r T hT hC
  have hSupport := cuspidal_has_singleton_support F r S
  have hC' : T'.toSubmodule ≤ Cusp := by
    by_contra hNot
    obtain ⟨Q', j', hj'⟩ := generalLinearCanonicalSummandRealization F r T'.toSubmodule
      hT'.isIrreducibleSubrepresentation
    obtain ⟨k, m, hm, S', P', h', hQ'⟩ := cuspidalSupportEveryPlace F r Q'
    let D' : IsobaricData F := Finset.univ.val.map
      (fun i => (⟨m i, (S' i).isoClass⟩ : PositiveRankCuspidalClass F))
    have hSupport' : Q'.HasCuspidalSupport.{0, 0} D' := ⟨k, m, hm, S', P', h', hQ', rfl⟩
    have he := cuspidalSupport_eq_of_matching_finiteConstituents F r T T' hT hT' hj hj'
      bad hmatch hSupport hSupport'
    have hm' := card_support_gt_one_of_not_le_cusp F r T' hT' hNot hj' hSupport'
    rw [← he, Multiset.card_singleton] at hm'
    exact (Nat.lt_irrefl 1) hm'
  obtain ⟨S', j', hj', hClosure'⟩ := realize_cuspidal_summand F r T' hT' hC'
  have he := cuspidalSupport_eq_of_matching_finiteConstituents F r T T' hT hT' hj hj'
    bad hmatch hSupport (cuspidal_has_singleton_support F r S')
  have hIso := (PositiveRankCuspidalClass.ofFixedRank_isoClass_eq_iff S S').mp
    (Multiset.singleton_inj.mp he)
  have hS := cuspidalOperatorMultiplicityOne F r S S' hIso
  have hSS' : S = S' := by
    cases S
    cases S'
    cases hS
    rfl
  apply Subrepresentation.ext
  rw [hClosure, hClosure', hSS']

end Langlands.Shimura.HarrisClozel
