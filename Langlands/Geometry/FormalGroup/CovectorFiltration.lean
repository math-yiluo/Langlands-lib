import Langlands.Geometry.FormalGroup.CovectorSummation

noncomputable section
open Filter
namespace Langlands.WittCovector

universe u
variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [CharP R p]
    {k : Type*} [Field k] [CharP k p] [PerfectRing k p] [Algebra k R]

namespace TailBound

/-- One step replaces the entries from `start - 1` on by elements of the
same ideal. At start zero, it squares the ideal. -/
def step (B : TailBound R) : TailBound R where
  start := B.start - 1
  ideal := B.ideal ^ ((if B.start = 0 then 1 else 0) + 1)
  exponent := B.exponent
  nilpotent := by
    rw [← pow_mul]
    exact le_bot_iff.mp ((Ideal.pow_le_pow_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans
      B.nilpotent.le)


/-- Iteration eventually forces every entry to vanish. -/
theorem eventually_step (B : TailBound R) :
    ∃ n, (step^[n] B).start = 0 ∧ (step^[n] B).ideal = ⊥ := by
  have aux (m : ℕ) : (step^[m] B).start = B.start - m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply']; simp only [step, ih, Nat.sub_sub]
  let C := step^[B.start] B
  have hc : C.start = 0 := by simp [C, aux]
  have hs (m : ℕ) : (step^[m] C).start = 0 ∧ (step^[m] C).ideal ≤ C.ideal ^ (m+1) := by
    induction m with
    | zero => simp [hc]
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      simp only [step, ih.1, ite_true, Nat.zero_sub, true_and]
      apply le_trans (Ideal.pow_le_pow_right (show 2 ≤ 1 + 1 by decide))
      rw [pow_two, pow_succ _ (m+1)]
      exact mul_le_mul' ih.2 (ih.2.trans (Ideal.pow_le_self (by omega)))
  refine ⟨B.exponent + B.start, ?_⟩
  rw [Function.iterate_add_apply]
  have h := hs C.exponent
  rw [C.nilpotent, le_bot_iff] at h
  have he : C.exponent = B.exponent := by
    suffices ∀ n : ℕ, (step^[n] B).exponent = B.exponent from this _
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih
  rw [he] at h
  exact h

end TailBound

namespace Full

variable {x y : Full p R}

private theorem coeff_layer {I : Ideal R} {m N j : ℕ}
    (hI : I ^ (m + 1) = ⊥) (hn : N + m ≤ j + 1) (hm : m ≤ 1)
    (hx : ∀ i ≥ N, x.coeff i ∈ I) (hy : ∀ i ≥ N, y.coeff i ∈ I) :
    (x + y).coeff j = x.coeff j + y.coeff j := by
  obtain ⟨n, he, h⟩ := ((eventually_addWindow x y j).and
    (eventually_ge_atTop (max N j + m))).exists
  rw [add_def, ← he, addWindow_stable hI h hx hy]
  have hs : max N j + m = j ∨ max N j + m = j+1 := by omega
  rcases hs with hs|hs
  · rw [hs]
    simp [addWindow, WittVector.add_coeff_zero]
  · rw [hs, addWindow_succ hI hn (by omega) le_rfl hx hy]
    simp [addWindow, WittVector.add_coeff_zero]

private theorem smul_layer {I : Ideal R} {m N j : ℕ}
    (hI : I ^ (m + 1) = ⊥) (hn : N + m ≤ j + 1) (hm : m ≤ 1)
    (hx : ∀ i ≥ N, x.coeff i ∈ I) (a : WittVector p k) :
    (a • x).coeff j = (inverseFrobeniusIter p k j a).coeff 0 • x.coeff j := by
  obtain ⟨n, he, h⟩ := ((eventually_smulWindow a x j).and
    (eventually_ge_atTop (max N j + m))).exists
  rw [smul_def, ← he, smulWindow_stable k hI h a hx]
  have hs : max N j + m = j ∨ max N j + m = j+1 := by omega
  have h0 : smulWindow k a x.coeff j j = (inverseFrobeniusIter p k j a).coeff 0 • x.coeff j := by
    rw [smulWindow, Nat.sub_self, WittVector.mul_coeff_zero, window_coeff,
      ite_eq_left (Nat.zero_le j), Nat.sub_zero, Algebra.smul_def, mul_comm]
    rfl
  rcases hs with hs|hs
  · rwa [hs]
  · rw [hs, smulWindow_succ k hI hn (by omega) le_rfl a hx, h0]

variable [Nontrivial R] {B : TailBound R}

private theorem layerCharP (p : ℕ) [Fact p.Prime] [CharP R p] (B : TailBound R) :
    CharP (R ⧸ B.step.ideal) p := by
  have he : B.step.ideal ≠ ⊤ := by
    intro he
    have h := B.step.nilpotent
    rw [he, Ideal.top_pow] at h
    exact top_ne_bot h
  let := Ideal.Quotient.nontrivial_iff.mpr he
  exact (CharP.charP_iff_prime_eq_zero (Fact.out : Nat.Prime p)).mpr (by rw [← map_natCast (Ideal.Quotient.mk B.step.ideal), CharP.cast_eq_zero, map_zero])

omit [Nontrivial R] in
private theorem layerPow (B : TailBound R) :
    B.ideal.map (Ideal.Quotient.mk B.step.ideal) ^ ((if B.start = 0 then 1 else 0)+1) = ⊥ := by
  rw [← Ideal.map_pow]
  change Ideal.map (Ideal.Quotient.mk B.step.ideal) B.step.ideal = ⊥
  rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]

theorem add_mod_step (hx : B.Contains x.coeff) (hy : B.Contains y.coeff)
    {j : ℕ} (hj : B.step.start ≤ j) :
    Ideal.Quotient.mk B.step.ideal ((x + y).coeff j) =
      Ideal.Quotient.mk B.step.ideal (x.coeff j) + Ideal.Quotient.mk B.step.ideal (y.coeff j) := by
  let := layerCharP p B
  let : Algebra (ZMod p) R := ZMod.algebra R p
  let q := Ideal.Quotient.mkₐ (ZMod p) B.step.ideal
  change (map q (x+y)).coeff j = (map q x).coeff j + (map q y).coeff j
  rw [map_add]
  change B.start - 1 ≤ j at hj
  exact coeff_layer (layerPow B) (N := B.start) (by split <;> omega) (by split <;> omega)
    (fun i hi => Ideal.mem_map_of_mem _ (hx i hi)) (fun i hi => Ideal.mem_map_of_mem _ (hy i hi))

theorem smul_mod_step (hx : B.Contains x.coeff) (a : WittVector p k)
    {j : ℕ} (hj : B.step.start ≤ j) :
    Ideal.Quotient.mk B.step.ideal ((a • x).coeff j) =
      Ideal.Quotient.mk B.step.ideal ((inverseFrobeniusIter p k j a).coeff 0 • x.coeff j) := by
  let := layerCharP p B
  let q := Ideal.Quotient.mkₐ k B.step.ideal
  change (map q (a • x)).coeff j = q _
  rw [map_smul, map_smul]
  change B.start - 1 ≤ j at hj
  exact smul_layer (layerPow B) (N := B.start) (by split <;> omega) (by split <;> omega)
    (fun i hi => Ideal.mem_map_of_mem _ (hx i hi)) a

theorem sum_mod_step {ι : Type*} {x : ι → Full p R} (hx : ∀ i, B.Contains (x i).coeff)
    {j : ℕ} (hj : B.step.start ≤ j) (s : Finset ι) :
    Ideal.Quotient.mk B.step.ideal ((∑ i ∈ s, x i).coeff j) =
      ∑ i ∈ s, Ideal.Quotient.mk B.step.ideal ((x i).coeff j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi,
      add_mod_step (hx i) (sum_contains hx s) hj, ih]

theorem sub_step (hx : B.Contains x.coeff) (hy : B.Contains y.coeff)
    (h : ∀ j ≥ B.step.start, Ideal.Quotient.mk B.step.ideal (x.coeff j) =
      Ideal.Quotient.mk B.step.ideal (y.coeff j)) : B.step.Contains (x - y).coeff := by
  intro j hj
  have hz : B.Contains (x - y).coeff := by rw [sub_eq_add_neg]; exact add_contains hx (neg_contains hy)
  have he := add_mod_step hz hy hj
  rw [sub_add_cancel, h j hj] at he
  exact Ideal.Quotient.eq_zero_iff_mem.mp (add_eq_right.mp he.symm)

omit [Nontrivial R] in
theorem Sparse.smul {ι : Type*} {x : ι → Full p R} (h : Sparse x) (a : ι → WittVector p k) :
    Sparse (fun i => a i • x i) := by
  obtain ⟨B,hb⟩ := h.bound
  refine ⟨⟨B, fun i => smul_contains (a i) (hb i)⟩, fun j => ?_⟩
  let n := max B.start j + B.exponent
  have aux {y : Full p R} (hy : B.Contains y.coeff) (c : WittVector p k) :
      (c • y).coeff j = smulWindow k c y.coeff n j := by
    obtain ⟨m,he,hm⟩ := ((eventually_smulWindow c y j).and (eventually_ge_atTop n)).exists
    exact he.symm.trans (smulWindow_stable k B.nilpotent hm c hy)
  have hf : ∀ᶠ i in cofinite, ∀ t ∈ Finset.range (n+1), (x i).coeff t = 0 :=
    (eventually_all_finset _).mpr fun t _ => h.finite t
  filter_upwards [hf] with i hi
  have hw : window p n (x i).coeff = 0 := by
    ext t
    rw [window_coeff, hi _ (Finset.mem_range.mpr (by omega)), WittVector.zero_coeff, ite_self]
  rw [aux (hb i), smulWindow, hw, zero_mul, WittVector.zero_coeff]

end Full
end Langlands.WittCovector
