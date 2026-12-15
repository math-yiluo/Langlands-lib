import Langlands.Covering.KazhdanPatterson.KPIsobaricBlockProduct
import Langlands.Global.GlobalPlaceTopologyFacts

/-! # Assembling isobaric parameters of smaller ranks -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Langlands.KazhdanPatterson
open Filter Langlands.Global Langlands.Automorphic Langlands.Unramified

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {r k : ℕ} {V : Finset (FinitePlace K)} {u : {v // v ∉ V} → Eigenvalues (r+1)}

/-- Almost everywhere factorization into two or more blocks with individual
exceptional sets. The block ranks are one more than their indices. -/
def KPLowerBlockProduct {K : Type} [Field K] [NumberField K] {r k : ℕ}
    {V : Finset (FinitePlace K)} (u : {v // v ∉ V} → Eigenvalues (r+1))
    (m : Fin k → ℕ) (W : Fin k → Finset (FinitePlace K))
    (z : ∀ i, {v // v ∉ W i} → Eigenvalues (m i + 1)) : Prop :=
  1 < k ∧ ∀ᶠ v in cofinite, ∀ (hv : v ∉ V) (hw : ∀ i, v ∉ W i),
    (u ⟨v,hv⟩).eulerPolynomial = ∏ i, (z i ⟨v,hw i⟩).eulerPolynomial

variable {m : Fin k → ℕ} {W : Fin k → Finset (FinitePlace K)}
  {z : ∀ i, {v // v ∉ W i} → Eigenvalues (m i + 1)}

omit [CompactSpace (AdeleQuotient K)] in
theorem KPLowerBlockProduct.rank_lt (h : KPLowerBlockProduct (V := V) u m W z) (i : Fin k) :
    m i < r := by
  let : Infinite (FinitePlace K) := numberField_finitePlaces_infinite K
  obtain ⟨v,he,hv,hw⟩ := (h.2.and (V.eventually_cofinite_notMem.and
    (eventually_all.mpr fun j => (W j).eventually_cofinite_notMem))).exists
  have hd := congrArg Polynomial.natDegree (he hv hw)
  rw [Polynomial.natDegree_prod _ _ (fun j _ => Eigenvalues.eulerPolynomial_ne_zero _)] at hd
  simp only [Eigenvalues.eulerPolynomial_natDegree, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hd
  have hi := Finset.single_le_sum (f := m) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hk := h.1
  omega

private theorem nonempty_blocks {l : ℕ} {a : Fin l → PositiveRankCuspidalClass K}
    (h : KPIsobaricBlockProduct (V := V) a u) : 0 < l := by
  let : Infinite (FinitePlace K) := numberField_finitePlaces_infinite K
  obtain ⟨s,_,hp⟩ := h
  obtain ⟨v,he,hv,hs⟩ := (hp.and (V.eventually_cofinite_notMem.and
    (SpectralSystem.familyExceptional s).eventually_cofinite_notMem)).exists
  by_contra! hl
  obtain rfl := Nat.eq_zero_of_le_zero hl
  have hd := congrArg Polynomial.natDegree (he hv hs)
  simp at hd

/-- Flatten the isobaric data of all blocks into a proper product. -/
theorem KPLowerBlockProduct.proper (h : KPLowerBlockProduct (V := V) u m W z)
    (hz : ∀ i, ∃ D, KPHasIsobaricParameters (V := W i) D (z i)) :
    ∃ l, l ≠ 1 ∧ ∃ a : Fin l → PositiveRankCuspidalClass K,
      KPIsobaricBlockProduct (V := V) a u := by
  classical
  choose D hD using hz
  choose l a _ ha using fun i => KPHasIsobaricParameters.iff_blocks.mp (hD i)
  have hl (i) : 0 < l i := nonempty_blocks (ha i)
  choose s hs hp using fun i => ha i
  let J := Σ i, Fin (l i)
  let e := Fintype.equivFin J
  let b := fun j => a (e.symm j).1 (e.symm j).2
  let t := fun j => s (e.symm j).1 (e.symm j).2
  have hk : k ≤ Fintype.card J := by
    let f : Fin k → J := fun i => ⟨i,⟨0,hl i⟩⟩
    have hf : Function.Injective f := fun _ _ hh => congrArg Sigma.fst hh
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  refine ⟨_,(h.1.trans_le hk).ne', b, t, fun j => hs _ _, ?_⟩
  filter_upwards [h.2, eventually_all.mpr hp,
    eventually_all.mpr fun i => (W i).eventually_cofinite_notMem,
    eventually_all.mpr fun i => (SpectralSystem.familyExceptional (s i)).eventually_cofinite_notMem]
    with v he ha' hw hs' hv ht
  rw [he hv hw]
  let f : J → Polynomial ℂ := fun j => (s j.1 j.2).eulerPolynomial v
    (SpectralSystem.not_mem_exceptional _ _ (hs' j.1) j.2)
  calc
    _ = ∏ j : J, f j := by
      rw [Fintype.prod_sigma]
      exact Finset.prod_congr rfl fun i _ => ha' i (hw i) (hs' i)
    _ = _ := by
      symm
      exact Fintype.prod_equiv e.symm _ _ fun _ => rfl

end Langlands.KazhdanPatterson
