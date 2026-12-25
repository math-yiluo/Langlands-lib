import Langlands.Endoscopy.CoTempered.StarSplitDerivative

/-! # Saturation of the highest derivative bound and separation of characters -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet ECR ECR.DerivativeRank Finsupp
open scoped Classical
universe u i j v w o r

private theorem starSigns {α : Type*} [Fintype α] (n : α → ℕ) (N : ℕ)
    (a : α → ℂ) (c : ℂ) (hn : N ≠ 0) (hb : ∑ i, n i ≤ N)
    (ha : ∀ i, a i = 1 ∨ a i = -1) (hc : c = 1 ∨ c = -1)
    (he : ∑ i, a i * ((N : ℂ)⁻¹ * n i) = c) :
    ∑ i, n i = N ∧ ∀ i, n i ≠ 0 → a i = c := by
  let m (i : α) := if a i = c then 0 else n i
  have hn' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have heq : ∑ i, n i = N + 2 * ∑ i, m i := by
    apply Nat.cast_injective (R := ℂ)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
    have hcc : c * c = 1 := by rcases hc with h | h <;> rw [h] <;> norm_num
    have hmul : (N : ℂ) = c * (∑ i, a i * ((N : ℂ)⁻¹ * n i)) * N := by
      rw [he, hcc, one_mul]
    rw [hmul]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [m]
    rcases ha i with hi | hi <;> rcases hc with h | h <;> rw [hi, h] <;>
      norm_num <;> field_simp <;> ring
  have hz : ∑ i, m i = 0 := by omega
  refine ⟨by omega, fun i hi => ?_⟩
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (m j))).mp hz i
    (Finset.mem_univ _)
  by_contra ne
  exact hi (by simpa [m, ne] using hz')

private theorem starSingleSplit {ι : Type v} [Fintype ι] (copies : Finset ι)
    (m : ι) (hm : m ∈ copies) : (copies.filter fun j => e m j ≠ 0).card = 1 := by
  have eq : (copies.filter fun j => e m j ≠ 0) = {m} := by
    ext j
    by_cases hj : j = m <;> simp [e, hj, hm]
  rw [eq, Finset.card_singleton]

private theorem starSeparate {ι : Type v} [Fintype ι] (P : GoodFamily ι)
    (copies : Finset ι) (hp : copies.Nonempty) (χ ψ : AddChar P.Full ℂ)
    (h : ∀ x : A ι, (copies.filter fun m => x m ≠ 0).card = 1 →
      χ (P.centralRelations.mkQ x) = ψ (P.centralRelations.mkQ x)) : χ = ψ := by
  have gen (m : ι) (hm : m ∈ copies) : χ (P.gen m) = ψ (P.gen m) := by
    exact h (e m) (starSingleSplit copies m hm)
  apply P.addChar_ext
  intro j
  by_cases hj : j ∈ copies
  · exact gen j hj
  obtain ⟨m, hm⟩ := hp
  have eq : (copies.filter fun l => (e m + e j) l ≠ 0) = {m} := by
    ext l
    rw [Finset.mem_filter]
    by_cases hl : l = j
    · have hne : j ≠ m := fun he => hj (he.symm ▸ hm)
      simp [hl, hj, hne]
    by_cases h' : l = m
    · subst l
      simp [e, hl, hm]
    simp [e, h', hl]
  have he := h (e m + e j) (by rw [eq, Finset.card_singleton])
  rw [map_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul] at he
  change χ (P.gen m) * χ (P.gen j) = ψ (P.gen m) * ψ (P.gen j) at he
  rw [gen m hm] at he
  exact mul_left_cancel₀ (AddChar.val_isUnit _ _).ne_zero he

set_option maxHeartbeats 800000 in
/-- Comparisons with exactly one nonzero selected entry saturate the packet bound at every target
label, force all contributing source characters to agree, and so give `StableDerivative` with
scalar one. -/
theorem starSplitDerivative : StarSplitDerivativeStatement.{u,i,j,v,w,o,r} := by
  intro U I J ι κ _ _ P Q L M s t F copies ε hp hinj hm idx k D hb hs hx
  let n (q : J) (a : L.Occ) := (F^k) (single (s (L.label a)) 1) (t q)
  have hD (a : L.Occ) (q : J) : D (L.label a) q = (k.factorial : ℂ)⁻¹ * n q a :=
    coeff_apply F k s t _ _
  have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have signs (j : M.Occ) (x : A ι) (h : (copies.filter fun m => x m ≠ 0).card = 1) :
      ∑ a, n (M.label j) a = k.factorial ∧ ∃ c : ℂ, ∀ a, n (M.label j) a ≠ 0 →
        L.pairing a (P.centralRelations.mkQ x) = c := by
    obtain ⟨y, hxy⟩ := hx x h
    have hq := congrArg (fun v : J →₀ ℂ => v (M.label j)) hxy
    simp only [finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, hD, M.packetVector_label hm] at hq
    have he := starSigns (n (M.label j)) k.factorial
      (fun a => L.pairing a (P.centralRelations.mkQ x)) (M.pairing j y)
      (Nat.factorial_ne_zero _) (hb _) (fun _ => GoodFamily.addChar_sign _ _)
      (GoodFamily.addChar_sign _ _) hq
    exact ⟨he.1, _, he.2⟩
  have total (j : M.Occ) : ∑ a, n (M.label j) a = k.factorial := by
    obtain ⟨m, hm⟩ := hp
    exact (signs j (e m) (starSingleSplit copies m hm)).1
  have sum (q : J) : (∑ a, D (L.label a)) q = (k.factorial : ℂ)⁻¹ * ↑(∑ a, n q a) := by
    simp only [finsetSum_apply, hD, Nat.cast_sum, Finset.mul_sum]
  have he : ε = 1 := by
    have h := sum (M.label idx)
    rw [hs, Finsupp.smul_apply, M.packetVector_label hm, AddChar.map_zero_eq_one, smul_eq_mul,
      mul_one, total, inv_mul_cancel₀ hk] at h
    exact h
  rw [he, one_smul] at hs
  have off (q : J) (hq : ¬∃ a, M.label a = q) : M.packetVector 0 q = 0 := by
    rw [PairedPacket.packetVector, finsetSum_apply]
    apply Finset.sum_eq_zero
    intro a _
    have hn : M.label a ≠ q := fun e => hq ⟨a,e⟩
    simp [hn]
  refine ⟨he, ?_, ?_, by rw [one_smul, hs]⟩
  · intro a q
    by_cases ha : n q a = 0
    · exact ⟨0, by rw [hD, ha, Nat.cast_zero, mul_zero]⟩
    have hq : ∃ j, M.label j = q := by
      by_contra hn
      have h := sum q
      rw [hs, off q hn, eq_comm, mul_eq_zero, or_iff_right (inv_ne_zero hk), Nat.cast_eq_zero] at h
      exact ha ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (n q j))).mp h a
        (Finset.mem_univ _))
    obtain ⟨j,rfl⟩ := hq
    have hz (b : L.Occ) (hba : b ≠ a) : n (M.label j) b = 0 := by
      by_contra hne
      apply hba
      apply hinj
      apply starSeparate P copies hp
      intro x h
      obtain ⟨c, hc⟩ := (signs j x h).2
      exact (hc b hne).trans (hc a ha).symm
    have hu := total j
    rw [Fintype.sum_eq_single a hz] at hu
    exact ⟨1, by rw [hD, hu, Nat.cast_one, inv_mul_cancel₀ hk]⟩
  · intro q
    rw [hs]
    by_cases hq : ∃ j, M.label j = q
    · obtain ⟨j,rfl⟩ := hq
      exact Or.inr (by rw [M.packetVector_label hm, AddChar.map_zero_eq_one])
    exact Or.inl (off q hq)

end Langlands.Endoscopy.CoTempered
