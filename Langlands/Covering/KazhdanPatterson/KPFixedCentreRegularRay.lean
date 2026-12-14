import Langlands.Covering.KazhdanPatterson.KPFixedCentreMomentFiniteness
import Langlands.Covering.KazhdanPatterson.KPFixedCentreRegularIsolation
import Mathlib.Data.List.OfFn

/-! # Finiteness and isolation at the extra regular place -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open BaseChange Multiplicative Unramified
open scoped Classical

variable {r : ℕ} {I : Type*}

/-- The factor common to both sides of the regular comparison has been cancelled.
The pullback degree may depend on the side. The source index is `none`. -/
def HasKPRegularWeightComparison (l : Option I → ℕ)
    (m : Option I → Multiset (Fin (r + 1) → ℂˣ)) (a : Option I → ℂ) : Prop :=
  ∀ w : StrictWeight (r + 1), w.val (Fin.last r) = 0 →
    let tr := fun i => ((m i).map (fun x => tupleWeightCharacter x (ofAdd (l i • w.val)))).sum
    HasSum (fun i => a (some i) * tr (some i)) (a none * tr none)

namespace HasKPRegularWeightComparison

private theorem tuple_exists {n : ℕ} (s : Multiset ℂ) (hs : s.card = n) :
    ∃ x : Fin n → ℂ, Finset.univ.val.map x = s := by
  have h : s.toList.length = n := by simpa using hs
  rw [← h]
  exact ⟨s.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩

private theorem padded_tuple {n : ℕ} (s : Multiset ℂ) (hs : s.card ≤ n) (hz : 0 ∉ s) :
    ∃ x : Fin n → ℂ, (s ≠ 0 → x ≠ 0) ∧
      ∀ k : ℕ, 0 < k → ∑ j, x j ^ k = (s.map (fun z => z ^ k)).sum := by
  let t := s + Multiset.replicate (n - s.card) (0 : ℂ)
  obtain ⟨x, hx⟩ := tuple_exists (n := n) t (by simp [t, Nat.add_sub_of_le hs])
  refine ⟨x, ?_, ?_⟩
  · intro hn he
    obtain ⟨z, h⟩ := Multiset.exists_mem_of_ne_zero hn
    have h' : z ∈ t := Multiset.mem_add.mpr (Or.inl h)
    rw [← hx] at h'
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp h'
    rw [he, Pi.zero_apply] at h
    exact hz h
  · intro k hk
    change (Finset.univ.val.map ((fun z : ℂ => z ^ k) ∘ x)).sum = _
    rw [← Multiset.map_map, hx]
    simp [t, zero_pow hk.ne']

variable {l : Option I → ℕ} {m : Option I → Multiset (Fin (r + 1) → ℂˣ)}
  {c : Option I → ℕ}

/-- Positive integral weights and a uniform bound on the number of exponents
suffice for finiteness of the contributing terms. -/
theorem finite (h : HasKPRegularWeightComparison l m (fun i => (c i : ℂ)))
    {n : ℕ} (hn : 0 < n) (hm : ∀ i, (m i).card ≤ n) :
    {i | c i ≠ 0 ∧ m i ≠ 0}.Finite := by
  let d : Fin (r + 1) → ℤ := fun i => (r : ℤ) - i.val
  have hd : StrictAnti d := fun _ _ hij => sub_lt_sub_left (Int.ofNat_lt.mpr hij) _
  let s := fun i => (m i).map (fun x => tupleWeightCharacter x (ofAdd (l i • d)))
  have hs (i) : (s i).card ≤ n := by simpa only [s, Multiset.card_map] using hm i
  have hz (i) : 0 ∉ s i := by
    intro hzero
    obtain ⟨z, _, hval⟩ := Multiset.mem_map.mp hzero
    let χ := tupleWeightCharacter z
    let g := ofAdd (l i • d)
    have he : χ g = 0 := hval
    have := χ.map_mul g g⁻¹
    simp [he] at this
  choose x hx hp using fun i => padded_tuple (s i) (hs i) (hz i)
  have htr : HasKPIntegralPowerTraces (fun i => x (some i)) (fun i => c (some i))
      (x none) (c none) := by
    intro k hk
    let w : StrictWeight (r + 1) := ⟨k • d, fun i j hij => by
      simp only [Pi.smul_apply, nsmul_eq_mul]
      exact mul_lt_mul_of_pos_left (hd hij) (by exact_mod_cast hk)⟩
    have hw : w.val (Fin.last r) = 0 := by simp [w, d]
    have eq (i : Option I) : ∑ j, x i j ^ k =
        ((m i).map (fun z => tupleWeightCharacter z (ofAdd (l i • w.val)))).sum := by
      rw [hp i k hk, show l i • w.val = k • (l i • d) from smul_comm _ _ _, ofAdd_nsmul]
      simp only [s, Multiset.map_map, Function.comp_def, map_pow]
    simp only [eq]
    exact h w hw
  refine ((htr.finite hn).image some).union (Set.finite_singleton none) |>.subset ?_
  rintro (_ | i) hi
  · exact Or.inr rfl
  · exact Or.inl ⟨i, ⟨hi.1, hx _ (by simpa [s] using hi.2)⟩, rfl⟩

/-- A comparison with integral weights supported at least wherever the desired
complex weights are nonzero supplies all the finiteness needed to isolate the
spherical parameter. Empty Jacquet multisets may occur at any number of indices. -/
theorem spherical_of_integral (h : HasKPRegularWeightComparison l m (fun i => (c i : ℂ)))
    (hl : ∀ i, l i ≠ 0) (b : Option I → Fin (r + 1) → ℂˣ)
    (spherical : Option I → Prop) (hsp : spherical none) (hs : HasWeylJacquetSupport b spherical m)
    {a : Option I → ℂ} (ha : HasKPRegularWeightComparison l m a)
    (hdom : ∀ i, a i ≠ 0 → c i ≠ 0)
    (z : ℂˣ) (hz : ∀ i, a i ≠ 0 → m i ≠ 0 → ∏ j, (b i ^ l i) j = z) :
    let label := fun i => Eigenvalues.power (Eigenvalues.ofTuple (b i)) (l i)
    HasSum (fun i => if spherical (some i) ∧ label (some i) = label none then a (some i) else 0)
      (a none) := by
  intro label
  let d (i : Option I) := if m i = 0 then 0 else a i
  have hds (i) (hi : d i ≠ 0) : a i ≠ 0 ∧ m i ≠ 0 := by
    unfold d at hi
    split at hi
    · contradiction
    · exact ⟨hi, by assumption⟩
  have he (i) (hi : spherical i) : d i = a i := by
    unfold d
    apply ite_eq_right
    rw [(hs i).2.1 hi]
    simp [weylTupleMultiset, Finset.univ_nonempty.ne_empty]
  have hf : (Function.support d).Finite := by
    have hb (i) : (m i).card ≤ Fintype.card (Equiv.Perm (Fin (r + 1))) := by
      simpa [weylTupleMultiset] using Multiset.card_le_card (hs i).1
    exact (h.finite (Fintype.card_pos) hb).subset fun i hi =>
      ⟨hdom i (hds i hi).1, (hds i hi).2⟩
  have h' : HasKPRegularWeightComparison l m d := by
    intro w hw tr
    have heq (i) : d i * tr i = a i * tr i := by
      by_cases hi : m i = 0 <;> simp [d, tr, hi]
    simp only [heq]
    exact ha w hw
  have hresult := hasSum_kpRegular_sourceSpectrum l hl b m spherical hsp hs d (hf.image _)
    z (fun i hi => hz i (hds i hi).1 (hds i hi).2) (fun _ => 1) (fun _ => one_ne_zero)
    (fun w hw => by simpa only [one_mul] using h' w hw)
  rw [he none hsp] at hresult
  refine hresult.congr_fun fun i => ?_
  by_cases hi : spherical (some i)
  · rw [he (some i) hi]
  · simp [hi]

end HasKPRegularWeightComparison
end Langlands.KazhdanPatterson
