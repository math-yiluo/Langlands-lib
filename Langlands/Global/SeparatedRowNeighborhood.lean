import Langlands.Global.RowFiberLocalization
import Langlands.Global.PrincipalAdelesDiscreteProof

/-! # Separated neighborhoods above compact finite sets -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open NumberField Set Langlands.Shimura

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
open Langlands.Automorphic.CuspidalWhittaker

variable {r : ℕ}
local notation "Af" => FiniteAdeles ℚ
local notation "V" => (Fin r → ℝ)
local notation "Y" => (Fin r → Af)
local notation "R" => (RowVector ℚ r)
private local instance : T2Space Af := Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : T2Space (Adeles ℚ) := adeles_t2Space ℚ
private local instance : LocallyCompactSpace (Adeles ℚ) := adeles_locallyCompactSpace ℚ
private local instance : LocallyCompactSpace R :=
  inferInstanceAs (LocallyCompactSpace (Fin 1 → Fin r → Adeles ℚ))
private local instance : T2Space R := inferInstanceAs (T2Space (Fin 1 → Fin r → Adeles ℚ))

/-- Pairs with no coordinate difference equal to a nonzero principal adele. -/
def separatedRowPairs (n : ℕ) : Set ((RowVector ℚ n) × (RowVector ℚ n)) :=
  {p | ∀ j : Fin n, ∀ t : ℚ, p.1 0 j - p.2 0 j = algebraMap ℚ (Adeles ℚ) t → t = 0}

theorem isOpen_separatedRowPairs (n : ℕ) : IsOpen (separatedRowPairs n) := by
  let S := (algebraMap ℚ (Adeles ℚ)) '' ({0}ᶜ : Set ℚ)
  have hsub : S ⊆ principalAdeles ℚ := by
    rintro _ ⟨t,_,rfl⟩
    exact ⟨t,rfl⟩
  let U : Set (principalAdeles ℚ) := Subtype.val ⁻¹' S
  let : DiscreteTopology (principalAdeles ℚ) := principalAdeles_discreteTopology ℚ
  have he : (Subtype.val : principalAdeles ℚ → Adeles ℚ) '' U = S :=
    image_preimage_eq_of_subset (fun z hz => ⟨⟨z,hsub hz⟩,rfl⟩)
  have hs : IsClosed S := he ▸ (principalAdeles_isClosed ℚ).isClosedEmbedding_subtypeVal.isClosedMap
    U (isClosed_discrete _)
  have heq : separatedRowPairs n = ⋂ j : Fin n,
      (fun p : (RowVector ℚ n) × (RowVector ℚ n) => p.1 0 j - p.2 0 j) ⁻¹' Sᶜ := by
    ext p
    rw [mem_iInter]
    constructor
    · rintro h j ⟨t,ht,heq⟩
      exact ht (h j t heq.symm)
    · intro h j t ht
      by_contra hn
      exact h j ⟨t,hn,ht.symm⟩
  rw [heq]
  exact isOpen_iInter_of_finite fun j => hs.isOpen_compl.preimage
    ((continuous_fst.matrix_elem 0 j).sub (continuous_snd.matrix_elem 0 j))

theorem joined_mem_separatedRowPairs (v : V) (x y : Y) :
    (joinRow r (v,x),joinRow r (v,y)) ∈ separatedRowPairs r := by
  intro j t ht
  change joinAdele (v j,x j) - joinAdele (v j,y j) = algebraMap ℚ (Adeles ℚ) t at ht
  rw [← map_sub, ← joinAdele_rational] at ht
  have he := congrArg Prod.fst (joinAdele.injective ht)
  change v j - v j = algebraMap ℚ ℝ t at he
  exact (algebraMap ℚ ℝ).injective (by rw [← he, sub_self, map_zero])

/-- For an arbitrary real center, shrink only the real neighborhood to obtain
one separated cutoff equal to one over the entire compact finite set. -/
theorem exists_separatedRowCutoff (v : V) {K : Set Y} (hK : IsCompact K) :
    ∃ (W : R → ℂ) (U : Set V), IsSeparatedRowCutoff W ∧ IsOpen U ∧ v ∈ U ∧
      ∀ u ∈ U, ∀ y ∈ K, W (joinRow r (u,y)) = 1 := by
  let S := joinRow r '' ({v} ×ˢ K)
  have hS : IsCompact S := (isCompact_singleton.prod hK).image (joinRow r).continuous
  have hSS : S ×ˢ S ⊆ separatedRowPairs r := by
    rintro ⟨_,_⟩ ⟨⟨⟨a,x⟩,⟨(rfl : a = v),_⟩,rfl⟩,⟨⟨b,y⟩,⟨(hb : b = a),_⟩,rfl⟩⟩
    subst b
    exact joined_mem_separatedRowPairs _ _ _
  obtain ⟨A,B,hA,hB,hSA,hSB,hAB⟩ := generalized_tube_lemma hS hS (isOpen_separatedRowPairs r) hSS
  obtain ⟨L,hL,hSL,hLAB⟩ := exists_compact_between hS (hA.inter hB) (subset_inter hSA hSB)
  obtain ⟨f,hf,hz,hs,-⟩ := exists_continuous_one_zero_of_isCompact hL (hA.inter hB).isClosed_compl
    (disjoint_compl_right_iff_subset.mpr hLAB)
  obtain ⟨U,N,hU,_,hv,hN,hUN⟩ := generalized_tube_lemma (isCompact_singleton (x := v)) hK
    (isOpen_interior.preimage (joinRow r).continuous) (image_subset_iff.mp hSL)
  let W := fun z => (f z : ℂ)
  have hmem {z} (h : W z ≠ 0) : z ∈ A ∩ B := by
    by_contra ht
    exact h (by simp [W,show f z = 0 from hz ht])
  refine ⟨W,U,⟨Complex.continuous_ofReal.comp f.continuous,
    hs.comp_left (g := Complex.ofReal) Complex.ofReal_zero,?_⟩,hU,hv rfl,?_⟩
  · intro z hw t ht
    by_contra h
    have hp : (ratRow ℚ r t + z,z) ∈ separatedRowPairs r := hAB ⟨(hmem h).1,(hmem hw).2⟩
    apply ht
    ext i j
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact hp j (t 0 j) (add_sub_cancel_right _ (z 0 j))
  · intro u hu y hy
    have h : joinRow r (u,y) ∈ interior L := hUN ⟨hu,hN hy⟩
    exact (congrArg Complex.ofReal (show f _ = 1 from hf (interior_subset h))).trans Complex.ofReal_one

end Langlands.Global.WeilSiegel
