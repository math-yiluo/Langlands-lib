import Langlands.Covering.KazhdanPatterson.CoverCuspidalAssociates
import Langlands.Covering.KazhdanPatterson.CoverCuspidalJordanHolderStatement
import Langlands.Covering.KazhdanPatterson.CoverCuspidalInputStatements
import Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryStatements
import Langlands.Covering.KazhdanPatterson.CoverLeviFunctorBasics
import Langlands.Covering.KazhdanPatterson.CoverRootCombinatorics
import Langlands.Representation.Exponents.DependentFamilyLengthTwoMatching
import Langlands.Representation.Exponents.ExactFunctorJordanHolderTransport
import Langlands.Representation.Filtration.ExactSmoothSubquotients
import Langlands.Representation.Filtration.JordanHolderComparisonProof
import Langlands.Representation.Filtration.JordanHolderTransportProof
import Langlands.Representation.Smooth.IrreducibleRealization
import Langlands.Representation.Tensor.SmoothSubquotients

/-! # Associated cuspidal data of covered standard Levis give the same composition factors,
from the parabolic geometry, the stages, the cuspidal theory and the geometric lemma -/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)
open Aubert.General (conjugationFunctor)

attribute [local instance] trivialCoefficientAction

universe u

section Helpers

variable {G : Type u} [Group G] [TopologicalSpace G]

private theorem smoothRep_subtype_ne_zero_of_exists {B C : SmoothRep.{0, u, u} ℂ G}
    (f : B.representation.IntertwiningMap C.representation)
    (S : Subrepresentation B.representation) (h : ∃ v ∈ S, f v ≠ 0) :
    SmoothRep.hom (SmoothRep.subtype B S) ≠ 0 ∧
      f.comp (SmoothRep.hom (SmoothRep.subtype B S)) ≠ 0 := by
  obtain ⟨v, hvS, hfv⟩ := h
  have hv : v ≠ 0 := fun h => hfv (by rw [h, map_zero])
  refine ⟨fun h => hv ?_, fun h => hfv ?_⟩
  · exact congrArg (fun φ => φ (⟨v, hvS⟩ : S.toSubmodule)) h
  · exact congrArg (fun φ => φ (⟨v, hvS⟩ : S.toSubmodule)) h

end Helpers

section Reduction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The subsets `J ⊆ L` with `k` elements: the index set of the family of Jacquet functors
`r^L_J` used to compare composition factors inside `M̃_L`. -/
abbrev RootSubsetsOfCard (L : Finset (Fin (r - 1))) (k : ℕ) : Type :=
  {J : Finset (Fin (r - 1)) // J ⊆ L ∧ J.card = k}

/-- **The rank-one count.** For a cuspidal datum `(X, θ)` with `L = X ∪ {c}`, `c ∉ X`, the
Jacquet modules `r^L_J (i^L_X θ)` along the subsets `J ⊆ L` with `|J| = |X|` have total length at
most two. The geometric lemma bounds each length by the number of full grades. A full grade
comes from a lift of a permutation `w` conjugating `M_X` onto `M_J` inside `M_L`. The rank-one
count determines `(J, w W_X)` from whether `w` keeps `c` and `c + 1` in order. -/
theorem sum_repLength_kpLeviJacquet_le_two
    (hgl : KPLeviCuspidalGeometricLemmaStatement.{u}) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    ∀ (X L : Finset (Fin (r - 1))) (c : Fin (r - 1)), c ∉ X → L = insert c X →
      ∀ (hXL : X ⊆ L) (k : ℕ), X.card = k →
      ∀ θ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ X), θ.IsIrreducible →
        IsKPStandardCuspidal σ D hn X θ →
        ∑ i : RootSubsetsOfCard L k, repLength ((kpLeviJacquet.{u, u} σ D hn i.2.1).obj
          ((kpLeviInduction.{u, u} σ D hn hXL).obj θ)).representation ≤ 2 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  classical
  intro X L c hc hL hXL k hk θ hθ hθc
  subst hL
  have H := fun i : RootSubsetsOfCard (insert c X) k =>
    hgl F r n σ D hn X i.1 (insert c X) hXL i.2.1 θ hθc
  choose m s full g hfull hnon hinj _ using H
  -- Each Jacquet module has length at most the number of its full grades.
  have hlen : ∀ i, repLength ((kpLeviJacquet.{u, u} σ D hn i.2.1).obj
      ((kpLeviInduction.{u, u} σ D hn hXL).obj θ)).representation ≤ ((full i).card : ℕ∞) := by
    intro i
    have h := repLength_eq_sum_of_filtration (s i)
    change repLength ((kpLeviJacquet.{u, u} σ D hn i.2.1).obj
      ((kpLeviInduction.{u, u} σ D hn hXL).obj θ)).representation = _ at h
    rw [h]
    calc ∑ j, repLength ((s i).gradedRepresentation j).ρ
        ≤ ∑ j, (if j ∈ full i then (1 : ℕ∞) else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hj : j ∈ full i
          · simp only [hj, ↓reduceIte]
            obtain ⟨-, -, hg, ⟨e⟩⟩ := hfull i j hj
            have h1 := repLength_congr (SmoothRep.equivOfIso e)
            have h2 : repLength ((conjugationFunctor (g i j) hg).obj θ).representation = 1 :=
              repLength_eq_one_iff.mpr ((isIrreducible_conjugationFunctor_obj_iff _ hg θ).mpr hθ)
            exact (h1.trans h2).le
          · simp only [hj, ↓reduceIte]
            rcases hnon i j hj with h | ⟨J', hJ', hc', -⟩
            · exact le_of_eq (repLength_eq_zero_iff.mpr h)
            · exfalso
              have := Finset.card_lt_card hJ'
              have := i.2.2
              omega
      _ = ((full i).card : ℕ∞) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- The permutations of the full grades.
  have hw : ∀ i j, ∃ w : Equiv.Perm (Fin r),
      j ∈ full i → projection σ (g i j) = GeneralLinear.permutation r F w := by
    intro i j
    by_cases hj : j ∈ full i
    · obtain ⟨w, hw⟩ := (hfull i j hj).2.1
      exact ⟨w, fun _ => hw⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose v hv using hw
  let S : Finset (Σ i : RootSubsetsOfCard (insert c X) k, Fin (m i)) :=
    Finset.univ.sigma full
  let f : (Σ i : RootSubsetsOfCard (insert c X) k, Fin (m i)) → Bool := fun p =>
    decide (v p.1 p.2 (rootLow c) < v p.1 p.2 (rootHigh c))
  have hinjOn : Set.InjOn f S := by
    rintro ⟨i, j⟩ hp ⟨i', j'⟩ hq hpq
    simp only [S, Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_univ, Set.mem_univ,
      Finset.mem_coe, true_and] at hp hq
    have hβ : v i j (rootLow c) < v i j (rootHigh c) ↔
        v i' j' (rootLow c) < v i' j' (rootHigh c) := by
      simpa [f] using hpq
    obtain ⟨hgL, -, hg, -⟩ := hfull i j hp
    obtain ⟨hgL', -, hg', -⟩ := hfull i' j' hq
    have hvL := (mem_kpStandardLevi_iff_rootSame σ (insert c X) (hv i j hp)).mp hgL
    have hv'L := (mem_kpStandardLevi_iff_rootSame σ (insert c X) (hv i' j' hq)).mp hgL'
    have hvJ := rootSame_iff_of_conj_mem_iff σ (hv i j hp) hg
    have hv'J := rootSame_iff_of_conj_mem_iff σ (hv i' j' hq) hg'
    obtain ⟨hJJ, hy⟩ := rankOne_eq_of_lt_iff hc hvL hv'L hvJ hv'J hβ
    have hii : i = i' := Subtype.ext hJJ
    subst hii
    have hmem : (g i j)⁻¹ * g i j' ∈ kpStandardLevi σ X := by
      rw [mem_kpStandardLevi_iff_rootSame σ X (w := (v i j)⁻¹ * v i j')
        (by rw [map_mul, map_inv, hv i j hp, hv i j' hq, map_mul, map_inv])]
      intro a
      have := hy (v i j' a)
      rwa [Equiv.symm_apply_apply] at this
    have := hinj i j hp j' hq hmem
    subst this
    rfl
  have hcard : S.card ≤ 2 := by
    have := Finset.card_le_card_of_injOn f (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinjOn
    simpa using this
  calc ∑ i : RootSubsetsOfCard (insert c X) k, repLength ((kpLeviJacquet.{u, u} σ D hn i.2.1).obj
        ((kpLeviInduction.{u, u} σ D hn hXL).obj θ)).representation
      ≤ ∑ i : RootSubsetsOfCard (insert c X) k, ((full i).card : ℕ∞) :=
        Finset.sum_le_sum fun i _ => hlen i
    _ = (S.card : ℕ∞) := by
        rw [Finset.card_sigma, Nat.cast_sum]
    _ ≤ 2 := by exact_mod_cast hcard

/-- **Detection.** Every irreducible subquotient `X` of `i^L_I ρ`, for a cuspidal datum
`(I, ρ)`, has a nonzero Jacquet module `r^L_J X` for some `J ⊆ L` with `|J| = |I|`: `X` embeds in
some `i^L_{J} θ` with `(J, θ)` cuspidal, `(J, θ)` is associated with `(I, ρ)`, and Frobenius
reciprocity applies. -/
theorem exists_nontrivial_kpLeviJacquet_of_isSubquotient
    (hgeo : KPLeviParabolicGeometryStatement.{u}) (hth : KPLeviCuspidalTheoryStatement.{u}) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    ∀ (I L : Finset (Fin (r - 1))) (hIL : I ⊆ L)
      (ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)),
      ρ.IsIrreducible → IsKPStandardCuspidal σ D hn I ρ →
      ∀ X : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ L), X.IsIrreducible →
        SmoothRep.IsSubquotient X ((kpLeviInduction.{u, u} σ D hn hIL).obj ρ) →
        ∃ (J : Finset (Fin (r - 1))) (hJL : J ⊆ L), J.card = I.card ∧
          Nontrivial ((kpLeviJacquet.{u, u} σ D hn hJL).obj X) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro I L hIL ρ hρ hρc X hX hXsub
  obtain ⟨J, hJL, θ, hθ, hθc, f, hf⟩ := (hth F r n σ D hn L).1 X hX
  obtain ⟨g, -, hassoc, hg, -⟩ := (hth F r n σ D hn L).2.2.1 I J hIL hJL ρ θ X hρ hρc hθ hθc hX
    hXsub (SmoothRep.IsSubrepresentation.isSubquotient ⟨f, hf⟩)
  have : Nontrivial X :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (kpStandardLevi σ L)) X.representation.asModule
  have hf₀ : SmoothRep.hom f ≠ 0 := by
    intro h
    exact LinearMap.ne_zero_of_injective (f := (SmoothRep.hom f).toLinearMap) hf
      (congrArg Representation.IntertwiningMap.toLinearMap h)
  exact ⟨J, hJL, (hgeo F r n σ D hn).2.2.2 I J g hassoc hg,
    kpLeviJacquet_nontrivial_of_map_ne_zero σ D hn hJL ((hgeo F r n σ D hn).2.1 J L hJL) X θ
      (SmoothRep.hom f) hf₀⟩

/-- A representation `Y` of `M̃_L` whose Jacquet modules along the subsets `J ⊆ L` with
`|J| = k` have total length one, with nonzero maps to `i^L_I ρ` and `i^L_{I'} ρ'`
(`|I| = |I'| = k`, `ρ, ρ'` irreducible), forces `i^L_I ρ ≅ i^L_{I'} ρ'`: by Frobenius
reciprocity `r^L_I Y` and `r^L_{I'} Y` are nonzero, so `I = I'` and `r^L_I Y` is irreducible. -/
theorem nonempty_equiv_of_sum_repLength_eq_one (hgeo : KPLeviParabolicGeometryStatement.{u}) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    ∀ (I I' L : Finset (Fin (r - 1))) (hIL : I ⊆ L) (hI'L : I' ⊆ L) (k : ℕ),
      I.card = k → I'.card = k →
      ∀ (ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
        (ρ' : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I')),
        ρ.IsIrreducible → ρ'.IsIrreducible →
        ∀ Y : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ L),
          ∑ i : RootSubsetsOfCard L k,
            repLength ((kpLeviJacquet.{u, u} σ D hn i.2.1).obj Y).representation = 1 →
          ∀ (f : Y.representation.IntertwiningMap
              ((kpLeviInduction.{u, u} σ D hn hIL).obj ρ).representation)
            (f' : Y.representation.IntertwiningMap
              ((kpLeviInduction.{u, u} σ D hn hI'L).obj ρ').representation),
            f ≠ 0 → f' ≠ 0 →
            Nonempty (((kpLeviInduction.{u, u} σ D hn hIL).obj ρ).representation.Equiv
              ((kpLeviInduction.{u, u} σ D hn hI'L).obj ρ').representation) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  classical
  intro I I' L hIL hI'L k hk hk' ρ ρ' hρ hρ' Y hY f f' hf hf'
  have h1 := kpLeviJacquet_nontrivial_of_map_ne_zero σ D hn hIL
    ((hgeo F r n σ D hn).2.1 I L hIL) Y ρ f hf
  have h2 := kpLeviJacquet_nontrivial_of_map_ne_zero σ D hn hI'L
    ((hgeo F r n σ D hn).2.1 I' L hI'L) Y ρ' f' hf'
  let len : RootSubsetsOfCard L k → ℕ∞ := fun j =>
    repLength ((kpLeviJacquet.{u, u} σ D hn j.2.1).obj Y).representation
  let i : RootSubsetsOfCard L k := ⟨I, hIL, hk⟩
  let i' : RootSubsetsOfCard L k := ⟨I', hI'L, hk'⟩
  have hpos1 : 1 ≤ len i := Order.one_le_iff_pos.mpr (repLength_pos_iff.mpr h1)
  have hpos2 : 1 ≤ len i' := Order.one_le_iff_pos.mpr (repLength_pos_iff.mpr h2)
  have hY' : ∑ j, len j = 1 := hY
  by_cases hII : I = I'
  · subst hII
    have hle : len i ≤ 1 := by
      rw [← hY']
      exact Finset.single_le_sum (f := len) (fun j _ => zero_le) (Finset.mem_univ i)
    have hirr : ((kpLeviJacquet.{u, u} σ D hn hIL).obj Y).IsIrreducible :=
      repLength_eq_one_iff.mp (le_antisymm hle hpos1)
    obtain ⟨E⟩ := kpLeviInduction_nonempty_iso_of_isIrreducible_jacquet σ D hn hIL
      ((hgeo F r n σ D hn).2.1 I L hIL) Y hirr ρ ρ' hρ hρ' f hf f' hf'
    exact ⟨SmoothRep.equivOfIso E⟩
  · exfalso
    have hne : i ≠ i' := fun h => hII (congrArg Subtype.val h)
    have hsum : len i + len i' ≤ ∑ j, len j := by
      rw [← Finset.sum_pair hne]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [hY'] at hsum
    have := (add_le_add hpos1 hpos2).trans hsum
    norm_num at this

/-- **The rank-one case.** Let `L = I ∪ {c}` with `c ∉ I`, `(I, ρ)` a cuspidal datum, and
`g ∈ M̃_L` a lift of a permutation matrix conjugating `M̃_I` onto `M̃_{I'}`, `ρ' ≅ ᵍρ`. Then
`i^L_I ρ` and `i^L_{I'} ρ'` have the same composition factors: the Jacquet functors `r^L_J`,
`J ⊆ L`, `|J| = |I|`, detect all irreducible subquotients, give both representations total
length at most two, and the nonzero intertwiners in both directions of the cuspidal theory
can be nonzero on a subrepresentation of total length one only if `i^L_I ρ ≅ i^L_{I'} ρ'`. -/
theorem haveSameJordanHolderFactors_kpLeviInduction_rankOne
    (hgeo : KPLeviParabolicGeometryStatement.{u}) (hst : KPLeviParabolicStagesStatement.{u})
    (hth : KPLeviCuspidalTheoryStatement.{u}) (hgl : KPLeviCuspidalGeometricLemmaStatement.{u}) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    ∀ (I I' L : Finset (Fin (r - 1))) (c : Fin (r - 1)), c ∉ I → L = insert c I →
      ∀ (hIL : I ⊆ L) (hI'L : I' ⊆ L)
        (ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
        (ρ' : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I')),
        ρ.IsIrreducible → IsKPStandardCuspidal σ D hn I ρ →
        ∀ g ∈ kpStandardLevi σ L, KPWeylAssociate σ I I' g →
        ∀ hg : (∀ x : σ.Extension,
            x ∈ kpStandardLevi σ I' ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I),
          Nonempty (ρ' ≅ (conjugationFunctor g hg).obj ρ) →
          HaveSameJordanHolderFactors
            (SmoothRep.toRep.obj ((kpLeviInduction.{u, u} σ D hn hIL).obj ρ))
            (SmoothRep.toRep.obj ((kpLeviInduction.{u, u} σ D hn hI'L).obj ρ')) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  classical
  intro I I' L c hc hL hIL hI'L ρ ρ' hρ hρc g hgL hassoc hg ⟨eρ⟩
  have hρ' : ρ'.IsIrreducible := SmoothRep.isIrreducible_of_iso eρ.symm
    ((isIrreducible_conjugationFunctor_obj_iff g hg ρ).mpr hρ)
  have hρ'c := IsKPStandardCuspidal.of_conjugate σ D hn hgeo hst hgl hIL hI'L
    ρ ρ' hρc g hgL hassoc hg ⟨eρ⟩
  have hcard : I'.card = I.card := (hgeo F r n σ D hn).2.2.2 I I' g hassoc hg
  obtain ⟨c', hc', hL'⟩ : ∃ c', c' ∉ I' ∧ L = insert c' I' := by
    have hLc : L.card = I.card + 1 := by rw [hL, Finset.card_insert_of_notMem hc]
    have h1 : (L \ I').card = 1 := by rw [Finset.card_sdiff_of_subset hI'L]; omega
    obtain ⟨c', hc'⟩ := Finset.card_eq_one.mp h1
    have hmem : c' ∈ L \ I' := by rw [hc']; exact Finset.mem_singleton_self c'
    rw [Finset.mem_sdiff] at hmem
    refine ⟨c', hmem.2, ?_⟩
    ext x
    rw [Finset.mem_insert]
    constructor
    · intro hx
      by_cases hxI : x ∈ I'
      · exact Or.inr hxI
      · left
        have : x ∈ L \ I' := Finset.mem_sdiff.mpr ⟨hx, hxI⟩
        rw [hc'] at this
        exact Finset.mem_singleton.mp this
    · rintro (rfl | hx)
      · exact hmem.1
      · exact hI'L hx
  obtain ⟨f, x, hfx⟩ := (hth F r n σ D hn L).2.2.2 I I' hIL hI'L ρ ρ' hρ hρc g hgL hassoc hg
    ⟨eρ⟩
  have hginv := Aubert.General.conjugationMembership_inv g hg
  let eρ' : ρ ≅ (conjugationFunctor g⁻¹ hginv).obj ρ' :=
    (Aubert.General.conjugationFunctorInvIsoApp g hg ρ).symm ≪≫
      (conjugationFunctor g⁻¹ hginv).mapIso eρ.symm
  obtain ⟨f', x', hfx'⟩ := (hth F r n σ D hn L).2.2.2 I' I hI'L hIL ρ' ρ hρ' hρ'c g⁻¹
    (inv_mem hgL) hassoc.inv hginv ⟨eρ'⟩
  have hA : SmoothRep.hom f ≠ 0 := fun h => hfx (by rw [h]; rfl)
  have hA' : SmoothRep.hom f' ≠ 0 := fun h => hfx' (by rw [h]; rfl)
  refine Aubert.General.RepresentedParabolic.haveSameJordanHolderFactors_of_dependentFamilyLength_le_two
    (J := fun i : RootSubsetsOfCard L I.card => kpLeviJacquet.{u, u} σ D hn i.2.1)
    (fun i => kpLeviJacquet_mapsShortExactIntertwiners σ D hn i.2.1
      ((hgeo F r n σ D hn).2.1 i.1 L i.2.1))
    _ _ ?_ ?_ ?_ ?_ (SmoothRep.hom f) (SmoothRep.hom f') hA hA' ?_ ?_
  · intro X hX hsub
    obtain ⟨J, hJL, hJc, hJ⟩ := exists_nontrivial_kpLeviJacquet_of_isSubquotient σ D hn hgeo hth
      I L hIL ρ hρ hρc X hX hsub
    exact ⟨⟨J, hJL, hJc⟩, hJ⟩
  · intro X hX hsub
    obtain ⟨J, hJL, hJc, hJ⟩ := exists_nontrivial_kpLeviJacquet_of_isSubquotient σ D hn hgeo hth
      I' L hI'L ρ' hρ' hρ'c X hX hsub
    exact ⟨⟨J, hJL, hJc.trans hcard⟩, hJ⟩
  · exact sum_repLength_kpLeviJacquet_le_two σ D hn hgl I L c hc hL hIL I.card rfl ρ hρ hρc
  · exact sum_repLength_kpLeviJacquet_le_two σ D hn hgl I' L c' hc' hL' hI'L I.card hcard ρ'
      hρ' hρ'c
  · intro S hS hAS
    obtain ⟨hι, hAι⟩ := smoothRep_subtype_ne_zero_of_exists (SmoothRep.hom f) S hAS
    exact nonempty_equiv_of_sum_repLength_eq_one σ D hn hgeo I I' L hIL hI'L I.card rfl hcard
      ρ ρ' hρ hρ' _ hS _ _ hι hAι
  · intro S hS hAS
    obtain ⟨hι, hAι⟩ := smoothRep_subtype_ne_zero_of_exists (SmoothRep.hom f') S hAS
    obtain ⟨E⟩ := nonempty_equiv_of_sum_repLength_eq_one σ D hn hgeo I' I L hI'L hIL I.card
      hcard rfl ρ' ρ hρ' hρ _ hS _ _ hι hAι
    exact ⟨E.symm⟩

/-- **Induction in stages.** Composition factors matched inside `M̃_L` stay matched after
inducing to `M̃_K ⊇ M̃_L`: `i^K_L` is exact, sends the subquotients of `i^L_I ρ` to subquotients
of `i^K_I ρ`, which has finite length, and `i^K_L ∘ i^L_I ≅ i^K_I`. -/
theorem haveSameJordanHolderFactors_kpLeviInduction_of_le
    (hgeo : KPLeviParabolicGeometryStatement.{u}) (hst : KPLeviParabolicStagesStatement.{u})
    (hth : KPLeviCuspidalTheoryStatement.{u}) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    ∀ (I I' L K : Finset (Fin (r - 1))) (hIL : I ⊆ L) (hI'L : I' ⊆ L) (hLK : L ⊆ K)
      (ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
      (ρ' : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I')),
      ρ.IsIrreducible → IsKPStandardCuspidal σ D hn I ρ →
      HaveSameJordanHolderFactors
        (SmoothRep.toRep.obj ((kpLeviInduction.{u, u} σ D hn hIL).obj ρ))
        (SmoothRep.toRep.obj ((kpLeviInduction.{u, u} σ D hn hI'L).obj ρ')) →
      HaveSameJordanHolderFactors
        (SmoothRep.toRep.obj ((kpLeviInduction.{u, u} σ D hn (hIL.trans hLK)).obj ρ))
        (SmoothRep.toRep.obj ((kpLeviInduction.{u, u} σ D hn (hI'L.trans hLK)).obj ρ')) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro I I' L K hIL hI'L hLK ρ ρ' hρ hρc h
  have hΦ := kpLeviInduction_mapsShortExactIntertwiners σ D hn hLK
    ((hgeo F r n σ D hn).2.2.1 L K hLK)
  obtain ⟨E⟩ := (hst F r n σ D hn).2 I L K hIL hLK
  obtain ⟨E'⟩ := (hst F r n σ D hn).2 I' L K hI'L hLK
  have hfinK := (hth F r n σ D hn K).2.1 I (hIL.trans hLK) ρ hρ hρc
  have h' := Aubert.General.RepresentedParabolic.haveSameJordanHolderFactors_map_of_mapsShortExactIntertwiners
    (kpLeviInduction.{u, u} σ D hn hLK) hΦ h (fun X hX =>
      Aubert.General.RepresentedParabolic.hasFiniteLength_of_isSubquotient hfinK
        (SmoothRep.IsSubquotient.of_iso_right (ExactSmoothTransport.map_isSubquotient _ hΦ hX)
          (E.app ρ)))
  exact haveSameJordanHolderFactors_transport h' (SmoothRep.equivOfIso (E.app ρ))
    (SmoothRep.equivOfIso (E'.app ρ'))

/-- **No descent.** If the permutation of a lift `g ∈ M̃_K` conjugating `M̃_I` onto `M̃_{I'}`
keeps `c` and `c + 1` in order for every root `c ∉ I`, then `I' = I`, `g ∈ M̃_I`, so
`ρ' ≅ ᵍρ ≅ ρ` and `i^K_{I'} ρ' ≅ i^K_I ρ`, which has finite length. -/
theorem haveSameJordanHolderFactors_kpLeviInduction_of_noDescent
    (hth : KPLeviCuspidalTheoryStatement.{u}) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    ∀ (K I I' : Finset (Fin (r - 1))) (hIK : I ⊆ K) (hI'K : I' ⊆ K)
      (ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
      (ρ' : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I')),
      ρ.IsIrreducible → IsKPStandardCuspidal σ D hn I ρ →
      ∀ (g : σ.Extension) (w : Equiv.Perm (Fin r)),
        projection σ g = GeneralLinear.permutation r F w →
        (∀ c ∉ I, w (rootLow c) < w (rootHigh c)) →
        ∀ hg : (∀ x : σ.Extension,
            x ∈ kpStandardLevi σ I' ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I),
          Nonempty (ρ' ≅ (conjugationFunctor g hg).obj ρ) →
          HaveSameJordanHolderFactors
            (SmoothRep.toRep.obj ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ))
            (SmoothRep.toRep.obj ((kpLeviInduction.{u, u} σ D hn hI'K).obj ρ')) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro K I I' hIK hI'K ρ ρ' hρ hρc g w hw hnd hg ⟨eρ⟩
  obtain ⟨hII, hwI⟩ := rootSame_of_noDescent (rootSame_iff_of_conj_mem_iff σ hw hg) hnd
  subst hII
  have hgI : g ∈ kpStandardLevi σ I' := (mem_kpStandardLevi_iff_rootSame σ I' hw).mpr hwI
  let e : ρ' ≅ ρ := eρ ≪≫ Aubert.General.conjugationFunctorInnerIso ⟨g, hgI⟩ ρ
  have hfin := (hth F r n σ D hn K).2.1 I' hIK ρ hρ hρc
  exact FactorMatchingProof.haveSameJordanHolderFactors_of_equiv
    (SmoothRep.equivOfIso ((kpLeviInduction.{u, u} σ D hn hIK).mapIso e.symm))
    (exists_hasCompositionSeriesLength_of_isFiniteLength _ hfin)

/-- **The chain.** Induction on the number of pairs of coordinates in different blocks of
`M_I` whose order the permutation of `g` reverses. Without descent this is the case above;
at a descent `c ∉ I` (necessarily `c ∈ K`), the adjacent swap `s` of the two blocks of `M_I`
meeting at `c` lifts to `h ∈ M̃_{I ∪ {c}}` conjugating `M̃_I` onto some `M̃_{I''}`; the rank-one
case compares `i_I ρ` with `i_{I''} (ʰρ)`, and `g h⁻¹` conjugates `M̃_{I''}` onto `M̃_{I'}` with
fewer reversed pairs. -/
theorem haveSameJordanHolderFactors_kpLeviInduction_of_card_descentPairs_le
    (hgeo : KPLeviParabolicGeometryStatement.{u}) (hst : KPLeviParabolicStagesStatement.{u})
    (hth : KPLeviCuspidalTheoryStatement.{u}) (hgl : KPLeviCuspidalGeometricLemmaStatement.{u}) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    ∀ (N : ℕ) (K I I' : Finset (Fin (r - 1))) (hIK : I ⊆ K) (hI'K : I' ⊆ K)
      (ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
      (ρ' : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I')),
      ρ.IsIrreducible → IsKPStandardCuspidal σ D hn I ρ →
      ∀ g ∈ kpStandardLevi σ K, ∀ w : Equiv.Perm (Fin r),
        projection σ g = GeneralLinear.permutation r F w →
        (descentPairs I w).card ≤ N →
        ∀ hg : (∀ x : σ.Extension,
            x ∈ kpStandardLevi σ I' ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I),
          Nonempty (ρ' ≅ (conjugationFunctor g hg).obj ρ) →
          HaveSameJordanHolderFactors
            (SmoothRep.toRep.obj ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ))
            (SmoothRep.toRep.obj ((kpLeviInduction.{u, u} σ D hn hI'K).obj ρ')) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro N
  induction N with
  | zero =>
    intro K I I' hIK hI'K ρ ρ' hρ hρc g hgK w hw hN hg hiso
    rcases exists_descent_or_noDescent I w with ⟨c, hc, hdesc⟩ | hnd
    · exfalso
      have hmem : (rootLow c, rootHigh c) ∈ descentPairs I w := by
        rw [mem_descentPairs]
        exact ⟨Fin.lt_def.mpr (by simp [rootLow, rootHigh]),
          fun h => hc ((rootSame_rootLow_rootHigh_iff c).mp h), hdesc⟩
      have := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    · exact haveSameJordanHolderFactors_kpLeviInduction_of_noDescent σ D hn hth K I I' hIK hI'K
        ρ ρ' hρ hρc g w hw hnd hg hiso
  | succ N ih =>
    intro K I I' hIK hI'K ρ ρ' hρ hρc g hgK w hw hN hg ⟨eρ⟩
    rcases exists_descent_or_noDescent I w with ⟨c, hc, hdesc⟩ | hnd
    swap
    · exact haveSameJordanHolderFactors_kpLeviInduction_of_noDescent σ D hn hth K I I' hIK hI'K
        ρ ρ' hρ hρc g w hw hnd hg ⟨eρ⟩
    have hwK := (mem_kpStandardLevi_iff_rootSame σ K hw).mp hgK
    have hcK : c ∈ K := mem_of_descent hwK hdesc
    have hwJ := rootSame_iff_of_conj_mem_iff σ hw hg
    obtain ⟨I'', s, hsL, hsRS, hsc, hord⟩ := exists_adjacentSwap I hc
    have hLK : insert c I ⊆ K := Finset.insert_subset hcK hIK
    have hIL : I ⊆ insert c I := Finset.subset_insert c I
    have hI''L : I'' ⊆ insert c I := subset_of_rootSame hIL hsL hsRS
    obtain ⟨h, hh⟩ := NormalizedTwoCocycle.Extension.projection_surjective σ
      (GeneralLinear.permutation r F s)
    have hhL : h ∈ kpStandardLevi σ (insert c I) :=
      (mem_kpStandardLevi_iff_rootSame σ _ hh).mpr hsL
    have hhc := conj_mem_iff_of_rootSame σ hh hsRS
    have hassoc : KPWeylAssociate σ I I'' h := ⟨s, hh⟩
    have hρ'' := (isIrreducible_conjugationFunctor_obj_iff h hhc ρ).mpr hρ
    have hρ''c := IsKPStandardCuspidal.of_conjugate σ D hn hgeo hst hgl hIL hI''L
      ρ ((conjugationFunctor h hhc).obj ρ) hρc h hhL hassoc hhc ⟨Iso.refl _⟩
    -- The rank-one step inside `M̃_{I ∪ {c}}`, induced to `M̃_K`.
    have h1 := haveSameJordanHolderFactors_kpLeviInduction_rankOne σ D hn hgeo hst hth hgl
      I I'' (insert c I) c hc rfl hIL hI''L ρ ((conjugationFunctor h hhc).obj ρ) hρ hρc h hhL
      hassoc hhc ⟨Iso.refl _⟩
    have h2 := haveSameJordanHolderFactors_kpLeviInduction_of_le σ D hn hgeo hst hth I I''
      (insert c I) K hIL hI''L hLK ρ ((conjugationFunctor h hhc).obj ρ) hρ hρc h1
    -- The remaining conjugation `g h⁻¹`.
    have hg'K : g * h⁻¹ ∈ kpStandardLevi σ K :=
      mul_mem hgK (inv_mem (kpStandardLevi_mono σ hLK hhL))
    have hw' : projection σ (g * h⁻¹) = GeneralLinear.permutation r F (w * s⁻¹) := by
      rw [map_mul, map_inv, hw, hh, map_mul, map_inv]
    have hw'J : ∀ a b, RootSame I' ((w * s⁻¹) a) ((w * s⁻¹) b) ↔ RootSame I'' a b := by
      intro a b
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hwJ, ← hsRS, Equiv.Perm.inv_def,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hg' := conj_mem_iff_of_rootSame σ hw' hw'J
    let eρ'' : ρ' ≅ (conjugationFunctor (g * h⁻¹) hg').obj ((conjugationFunctor h hhc).obj ρ) :=
      eρ ≪≫ conjugationFunctorObjCongr (inv_mul_cancel_right g h).symm hg
          (Aubert.General.conjugationMembership_mul h (g * h⁻¹) hhc hg') ρ ≪≫
        (Aubert.General.conjugationFunctorCompIsoApp h (g * h⁻¹) hhc hg' ρ).symm
    have hlt := card_descentPairs_mul_inv_lt hc hsRS hsc hord hwJ hdesc
    have h3 := ih K I'' I' (hI''L.trans hLK) hI'K ((conjugationFunctor h hhc).obj ρ) ρ' hρ''
      hρ''c (g * h⁻¹) hg'K (w * s⁻¹) hw' (by omega) hg' ⟨eρ''⟩
    exact haveSameJordanHolderFactors_trans ℂ (kpStandardLevi σ K) _ _ _ h2 h3

/-- **Bernstein–Zelevinsky 2.9 (i) ⇒ (iii) for covered standard Levis of `GL_r`**, from the
parabolic geometry, the stages, the basic cuspidal theory and the geometric lemma. -/
theorem kpLeviCuspidalJordanHolder_of_inputs
    (hgeo : KPLeviParabolicGeometryStatement.{u}) (hst : KPLeviParabolicStagesStatement.{u})
    (hth : KPLeviCuspidalTheoryStatement.{u}) (hgl : KPLeviCuspidalGeometricLemmaStatement.{u}) :
    KPLeviCuspidalJordanHolderStatement.{u} := by
  intro F _ _ _ _ r n σ D hn K I I' hIK hI'K ρ ρ' hρ hρc g hgK hassoc hg hiso
  obtain ⟨w, hw⟩ := hassoc
  exact haveSameJordanHolderFactors_kpLeviInduction_of_card_descentPairs_le σ D hn hgeo hst hth
    hgl _ K I I' hIK hI'K ρ ρ' hρ hρc g hgK w hw le_rfl hg hiso

end Reduction

end Langlands.KazhdanPatterson
