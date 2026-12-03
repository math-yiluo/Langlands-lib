import Langlands.Covering.KazhdanPatterson.KPUniformJacquetDetection
import Langlands.Representation.Aubert.General.LengthTwoExtraction
import Langlands.Representation.Classification.TwoSupercuspidalAdjacentStructure
import Langlands.Representation.Smooth.LengthTwoEndpoints
import Langlands.Representation.Induction.SplitStagesComparison
import Langlands.Representation.Parabolic.FlattenedTensorOccurrences
import Langlands.Representation.Filtration.ZeroFactorDeletionProof

/-! # The two Jacquet factors of a reducible uniform cuspidal induction -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General
open Classification.TwoSupercuspidalAdjacent (twoStep_pieces_of_exact second_factor_of_series)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n d : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

set_option maxHeartbeats 1500000 in
/-- A nonzero map into a covered standard induction identifies an irreducible Jacquet module
with the irreducible inducing representation. -/
def kpLeviJacquetEquivOfNonzero {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K)
    (Y : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K))
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hY : letI := D.topology; ((kpLeviJacquet σ D hn hIK).obj Y).IsIrreducible)
    (hA : letI := D.topology; A.IsIrreducible)
    (f : letI := D.topology; Y.representation.IntertwiningMap
      ((kpLeviInduction σ D hn hIK).obj A).representation)
    (hf : f ≠ 0) :
    letI := D.topology
    ((kpLeviJacquet σ D hn hIK).obj Y).representation.Equiv A.representation := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let := (kpStandardLevi_isClosed σ D hn K).locallyCompactSpace
  have hU := (kpStandardUnipotent_isClosed σ D hn I).preimage
    (continuous_subtype_val (p := fun x => x ∈ kpStandardLevi σ K))
  have hUc := (kpLeviParabolicGeometry F r n σ D hn).2.1 I K hIK
  let h := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK
  have hδ := isUnimodularModulus_of_isLimitOfCompactSubgroups _ hU hUc
  let e := subgroupOfContinuousEquiv (kpStandardLevi_mono σ hIK)
  have hJ : ((jacquetFunctor h hU).obj Y).IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff _ e.symm).mp hY
  have hA' : ((SmoothRep.pullbackFunctor e).obj A).IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff A.representation e).mpr hA
  let φ := FirstAdjointness.equivalenceOfIrreducibleJacquet h hU hδ Y
    ((SmoothRep.pullbackFunctor e).obj A) hJ hA' f hf
  exact (Induction.restrictAlongEquiv e.symm.toMonoidHom φ).trans
    (SmoothRep.equivOfIso (SmoothRep.pullbackSymmIso e A))

set_option maxHeartbeats 1500000 in
/-- If the Weyl transporters of `I` inside `K` have two classes modulo the inducing Levi, the
zero geometric grades can be removed to give the two prescribed Jacquet factors. -/
theorem kpLeviSelfJacquet_two_factor_filtration
    (hgeo : KPLeviCuspidalGeometricLemmaStatement.{u})
    (I K : Finset (Fin (r - 1))) (hIK : I ⊆ K)
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hA : IsKPStandardCuspidal σ D hn I A)
    (w : σ.Extension) (hwK : w ∈ kpStandardLevi σ K) (hwI : w ∉ kpStandardLevi σ I)
    (hw : KPWeylAssociate σ I I w)
    (hconj : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ w⁻¹ * x * w ∈ kpStandardLevi σ I)
    (hc : ∀ g ∈ kpStandardLevi σ K, KPWeylAssociate σ I I g →
      (∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I) →
      g ∈ kpStandardLevi σ I ∨ g⁻¹ * w ∈ kpStandardLevi σ I) :
    letI := D.topology
    ∃ (s : ObjectRepFiltration ((kpLeviJacquet σ D hn hIK).obj
        ((kpLeviInduction σ D hn hIK).obj A)).obj 2) (e : Equiv.Perm (Fin 2)),
      Nonempty ((s.gradedRepresentation (e 0)).ρ.Equiv A.representation) ∧
      Nonempty ((s.gradedRepresentation (e 1)).ρ.Equiv ((conjugationFunctor w hconj).obj A).representation) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let R := (kpLeviJacquet σ D hn hIK).obj ((kpLeviInduction σ D hn hIK).obj A)
  obtain ⟨l, s, full, g, hfull, hproper, hinj, hsurj⟩ := hgeo F r n σ D hn I I K hIK hIK A hA
  have hzero (i : Fin l) (hi : i ∉ full) : Subsingleton (s.gradedRepresentation i) := by
    obtain h | ⟨L, hL, hcard, _⟩ := hproper i hi
    · exact h
    · exact ((Finset.card_lt_card hL).ne hcard).elim
  obtain ⟨j₀, hj₀, hg₀⟩ := hsurj 1 (one_mem _) (KPWeylAssociate.one σ I) (by intro x; simp)
  have hg₀' : g j₀ ∈ kpStandardLevi σ I := by
    simpa only [mul_one, Subgroup.inv_mem_iff] using hg₀
  obtain ⟨j₁, hj₁, hg₁⟩ := hsurj w hwK hw hconj
  have hj : j₀ ≠ j₁ := by
    intro h
    rw [← h] at hg₁
    apply hwI
    simpa only [mul_inv_cancel_left] using (kpStandardLevi σ I).mul_mem hg₀' hg₁
  let points : Fin 2 → {j : Fin l // j ∈ full} := ![⟨j₀, hj₀⟩, ⟨j₁, hj₁⟩]
  have hpoints : Function.Bijective points := by
    constructor
    · intro i j h
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hj (congrArg Subtype.val h)).elim
      · exact (hj (congrArg Subtype.val h).symm).elim
      · rfl
    · rintro ⟨i, hi⟩
      obtain ⟨hK, hWeyl, hgi, _⟩ := hfull i hi
      rcases hc (g i) hK hWeyl hgi with h | h
      · refine ⟨0, Subtype.ext (hinj i hi j₀ hj₀ ?_).symm⟩
        exact (kpStandardLevi σ I).mul_mem ((kpStandardLevi σ I).inv_mem h) hg₀'
      · refine ⟨1, Subtype.ext (hinj i hi j₁ hj₁ ?_).symm⟩
        have hprod := (kpStandardLevi σ I).mul_mem h ((kpStandardLevi σ I).inv_mem hg₁)
        have heq : (g i)⁻¹ * w * ((g j₁)⁻¹ * w)⁻¹ = (g i)⁻¹ * g j₁ := by group
        rwa [heq] at hprod
  let π := Equiv.ofBijective points hpoints
  obtain ⟨k, a, t, ht⟩ := ObjectRepFiltration.zeroFactorDeletionTheorem
    ℂ (kpStandardLevi σ I) R.obj l s (fun i => i ∈ full) hzero
  have hk : k = 2 := by
    simpa using Nat.card_congr (a.trans π.symm)
  subst k
  let η : Equiv.Perm (Fin 2) := π.trans a.symm
  have hh (i : Fin 2) : (a (η i)).val = (points i).val :=
    congrArg Subtype.val (a.apply_symm_apply (π i))
  refine ⟨t, η, ?_, ?_⟩
  · obtain ⟨_, _, hgi, ⟨E⟩⟩ := hfull j₀ hj₀
    obtain ⟨f⟩ := ht (η 0)
    rw [hh 0] at f
    exact ⟨f.trans (SmoothRep.equivOfIso (E ≪≫ conjugationFunctorInnerIso ⟨_, hg₀'⟩ A))⟩
  · obtain ⟨_, _, hgi, ⟨E⟩⟩ := hfull j₁ hj₁
    obtain ⟨f⟩ := ht (η 1)
    rw [hh 1] at f
    have hinv : w⁻¹ * g j₁ ∈ kpStandardLevi σ I := by
      simpa only [mul_inv_rev, inv_inv] using (kpStandardLevi σ I).inv_mem hg₁
    exact ⟨f.trans (SmoothRep.equivOfIso (E ≪≫ conjugationFunctorObjIsoOfInvMulMem hconj hgi hinv A))⟩

variable (hgeo : KPLeviCuspidalGeometricLemmaStatement.{u})
  (hstages : KPLeviParabolicStagesStatement.{u})
  (I K : Finset (Fin (r - 1))) (hIK : I ⊆ K)
  (hd : 0 < d) (hI : ∀ i, (kpRootShape r I).size i = d)
  (A A' : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))

local notation "V" => Functor.obj (kpLeviInduction σ D hn hIK) A
local notation "R" => kpLeviJacquet σ D hn hIK

include hgeo hstages hd hI in
set_option maxHeartbeats 2000000 in
/-- If the uniform Jacquet module has two distinct simple factors, a proper nonzero invariant
subspace of the induction and its quotient are simple. Their Jacquet factors are the inducing
representation and the other geometric factor, respectively. -/
theorem kpUniformRankOneJacquet_of_filtration
    (hA : letI := D.topology; A.IsIrreducible)
    (hA' : letI := D.topology; A'.IsIrreducible)
    (hc : IsKPStandardCuspidal σ D hn I A)
    (hne : letI := D.topology; IsEmpty (A.representation.Equiv A'.representation))
    (s : letI := D.topology; ObjectRepFiltration ((R).obj V).obj 2)
    (hs : letI := D.topology; ∃ e : Equiv.Perm (Fin 2),
      Nonempty ((s.gradedRepresentation (e 0)).ρ.Equiv A.representation) ∧
      Nonempty ((s.gradedRepresentation (e 1)).ρ.Equiv A'.representation))
    (S : letI := D.topology; Subrepresentation (V).representation)
    (hS0 : S ≠ ⊥) (hS1 : S ≠ ⊤) :
    letI := D.topology
    ((V).subrepresentation S).IsIrreducible ∧ ((V).quotient S).IsIrreducible ∧
      Nonempty (((R).obj ((V).subrepresentation S)).representation.Equiv A.representation) ∧
      Nonempty (((R).obj ((V).quotient S)).representation.Equiv A'.representation) := by
  let : TopologicalSpace σ.Extension := D.topology
  obtain ⟨e, ⟨e₀⟩, ⟨e₁⟩⟩ := hs
  have hpieces (i : Fin 2) : Nonempty ((s.gradedRepresentation i).ρ.Equiv A.representation) ∨
      Nonempty ((s.gradedRepresentation i).ρ.Equiv A'.representation) := by
    obtain ⟨i, rfl⟩ := e.surjective i
    fin_cases i
    · exact Or.inl ⟨e₀⟩
    · exact Or.inr ⟨e₁⟩
  have hsimple : s.HasSimpleFactors := fun i => by
    rcases hpieces i with h | h
    · obtain ⟨φ⟩ := h
      exact CuspidalSupport.JacquetLength.isIrreducible_of_equiv φ.symm hA
    · obtain ⟨φ⟩ := h
      exact CuspidalSupport.JacquetLength.isIrreducible_of_equiv φ.symm hA'
  have hslen : repLength ((R).obj V).representation = 2 := repLength_eq_of_hasSimpleFactors s hsimple
  have hsVA : SmoothRep.IsSubquotient V ((kpLeviJacquet σ D hn (Finset.Subset.rfl : K ⊆ K)).obj V) :=
    (Classification.SegmentHeadSupport.isSubquotient_refl V).of_iso_right
      (kpLeviJacquet_identityIso σ D hn K V).symm
  have hVlen := kpUniformJacquet_repLength_le σ D hn hgeo hstages I K K hIK Finset.Subset.rfl
    hd hI A hc V hsVA 2 hslen.le
  obtain ⟨hSubLen, hQuotLen⟩ := SmoothRep.subrepresentation_quotient_length_eq_one V hVlen S hS0 hS1
  let B := (V).subrepresentation S
  let C := (V).quotient S
  have hB := repLength_eq_one_iff.mp hSubLen
  have hC := repLength_eq_one_iff.mp hQuotLen
  have hBne := repLength_pos_iff.mp (show 0 < repLength B.representation by rw [hSubLen]; exact zero_lt_one)
  have hCne := repLength_pos_iff.mp (show 0 < repLength C.representation by rw [hQuotLen]; exact zero_lt_one)
  have hBsub := Classification.SegmentHeadSupport.isSubquotient_trans
    ((V).subrepresentation_isSubrepresentation S).isSubquotient hsVA
  have hCsub := Classification.SegmentHeadSupport.isSubquotient_trans
    ((V).quotient_isQuotient S).isSubquotient hsVA
  obtain ⟨_, hRBne⟩ := kpUniformJacquet_detects_nontrivial σ D hn hgeo hstages I K K hIK
    Finset.Subset.rfl hd hI A hc B hBsub hBne
  obtain ⟨_, hRCne⟩ := kpUniformJacquet_detects_nontrivial σ D hn hgeo hstages I K K hIK
    Finset.Subset.rfl hd hI A hc C hCsub hCne
  let f := (V).subtype S
  let q := (V).mkQ S
  have hseq := SmoothRep.subrepresentation_quotient_shortExact V S
  obtain ⟨hf, hx, hq⟩ := kpLeviJacquet_isExact σ D hn hIK B V C f q hseq.1 hseq.2.1 hseq.2.2
  obtain ⟨hRB, hRC⟩ := SmoothRep.isIrreducible_endpoints_of_shortExact_length_two
    ⟨hf, hq, hx⟩ hslen hRBne hRCne
  have hf₀ : SmoothRep.hom f ≠ 0 := by
    obtain ⟨x, y, hxy⟩ := hBne
    intro h
    apply hxy (hseq.1 ?_)
    rw [h]
    rfl
  let ψ := kpLeviJacquetEquivOfNonzero σ D hn hIK B A hRB hA (SmoothRep.hom f) hf₀
  let t := LengthTwo.twoStep (SmoothRep.hom ((R).map f)).range
  obtain ⟨⟨φ₀⟩, ⟨φ₁⟩⟩ := twoStep_pieces_of_exact (SmoothRep.hom ((R).map f))
    (SmoothRep.hom ((R).map q)) hf hq hx
  have ht : t.HasSimpleFactors := by
    intro i
    fin_cases i
    · exact CuspidalSupport.JacquetLength.isIrreducible_of_equiv φ₀.symm hRB
    · exact CuspidalSupport.JacquetLength.isIrreducible_of_equiv φ₁.symm hRC
  have hnBoth : ¬ (Nonempty ((s.gradedRepresentation 0).ρ.Equiv A.representation) ∧
      Nonempty ((s.gradedRepresentation 1).ρ.Equiv A.representation)) := by
    rintro ⟨⟨g₀⟩, ⟨g₁⟩⟩
    have he (j : Fin 2) : Nonempty ((s.gradedRepresentation j).ρ.Equiv A.representation) := by
      fin_cases j
      · exact ⟨g₀⟩
      · exact ⟨g₁⟩
    obtain ⟨g⟩ := he (e 1)
    exact hne.false (g.symm.trans e₁)
  obtain ⟨φ⟩ := second_factor_of_series s t hsimple ht hpieces hnBoth ⟨φ₀.trans ψ⟩
  exact ⟨hB, hC, ⟨ψ⟩, ⟨φ₁.symm.trans φ⟩⟩

end Langlands.KazhdanPatterson
