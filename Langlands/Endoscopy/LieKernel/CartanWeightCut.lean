import Mathlib.Order.WellFoundedSet
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! # Removing small positive weights on a lattice -/

namespace Langlands.Endoscopy.LieKernel.CartanTruncation

variable {L ι : Type*} [AddCommGroup L] [Fintype ι] (w : ι → L →+ ℤ)

/-- Each positive coordinate can be reduced by subtracting one of a fixed finite
set of elements, without increasing the positive part of any coordinate. -/
private theorem weight_steps (i : ι) :
    ∃ s : Finset L, ∀ x, 0 < w i x → ∃ z ∈ s, 0 < w i z ∧
      ∀ j, (w j (x - z)).toNat ≤ (w j x).toNat := by
  classical
  let neg := fun (x : L) (j : ι) => (-w j x).toNat
  let T := neg '' {x | 0 < w i x}
  let A := {a | Minimal (· ∈ T) a}
  have hA : A.Finite := by
    apply WellQuasiOrderedLE.finite_of_isAntichain
    intro a ha b hb hne hab
    exact hne (le_antisymm hab (hb.2 ha.1 hab))
  have rep (a : A) : ∃ z, 0 < w i z ∧ neg z = a.val := a.property.1
  choose f hf using rep
  have := hA.fintype
  refine ⟨Finset.univ.image f, fun x hx => ?_⟩
  obtain ⟨b, hb, hb'⟩ := (Set.isPWO_of_wellQuasiOrderedLE T).exists_le_minimal
    (Set.mem_image_of_mem neg (show x ∈ {z | 0 < w i z} from hx))
  let a : A := ⟨b, hb'⟩
  refine ⟨f a, Finset.mem_image_of_mem _ (Finset.mem_univ _), (hf a).1, fun j => ?_⟩
  have h : neg (f a) j ≤ neg x j := (congrFun (hf a).2 j).trans_le (hb j)
  dsimp [neg] at h
  rw [map_sub]
  omega

/-- A polynomial list of shifts suffices to make all weights up to the threshold
nonpositive. There is no rank or injectivity hypothesis on the family of weights. -/
theorem weight_cut (b : ℕ) :
    ∃ A d : ℕ, 0 < A ∧ ∀ n : ℕ, ∃ s : Finset L,
      s.card ≤ A * (n + 1) ^ d ∧ ∀ x : L, ∃ z ∈ s, ∀ i,
        w i x ≤ ↑(b * (n + 1)) → w i (x - z) ≤ 0 := by
  classical
  choose S hS using weight_steps w
  let R := Finset.univ.biUnion S
  let d := Fintype.card R
  let k := Fintype.card ι * b
  refine ⟨(k + 1) ^ d, d, by positivity, fun n => ?_⟩
  let N := b * (n + 1)
  let q := fun x => ∑ i, min N (w i x).toNat
  let val := fun c : R → ℕ => ∑ z : R, c z • z.val
  have aux (x : L) : ∃ c : R → ℕ, (∀ z, c z ≤ q x) ∧
      ∀ i, w i x ≤ ↑N → w i (x - val c) ≤ 0 := by
    induction x using (measure q).wf.induction with
    | h x ih =>
    by_cases h : ∃ i, 0 < w i x ∧ w i x ≤ ↑N
    · obtain ⟨i, hi, hi'⟩ := h
      obtain ⟨z, hz, hz', hle⟩ := hS i x hi
      have hlt : q (x - z) < q x := by
        refine Finset.sum_lt_sum (fun j _ => min_le_min_left N (hle j))
          ⟨i, Finset.mem_univ _, ?_⟩
        rw [map_sub]
        omega
      obtain ⟨c, hc, hw⟩ := ih (x - z) hlt
      let r : R := ⟨z, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hz⟩⟩
      let c' := fun j => c j + if j = r then 1 else 0
      have hv : val c' = val c + z := by
        simp [val, c', add_smul, Finset.sum_add_distrib, ite_smul, r]
      refine ⟨c', fun j => ?_, fun j hj => ?_⟩
      · have := hc j
        dsimp [c']
        split <;> omega
      · rw [hv, add_comm, ← sub_sub]
        apply hw
        have := hle j
        omega
    · refine ⟨fun _ => 0, fun _ => Nat.zero_le _, fun i hi => ?_⟩
      simpa [val] using (not_lt.mp (fun h' => h ⟨i, h', hi⟩) : w i x ≤ 0)
  let m := k * (n + 1)
  let V := fun c : R → Fin (m + 1) => val (fun r => c r)
  refine ⟨Finset.univ.image V, ?_, fun x => ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
    exact Nat.pow_le_pow_left (show m + 1 ≤ (k + 1) * (n + 1) by
      dsimp [m]
      rw [add_mul, one_mul]
      omega) d
  · obtain ⟨c, hc, hw⟩ := aux x
    have hq : q x ≤ m := calc
      _ ≤ ∑ _ : ι, N := Finset.sum_le_sum fun _ _ => min_le_left _ _
      _ = m := by simp [N, m, k, mul_assoc]
    let f := fun r => (⟨c r, Nat.lt_succ_of_le ((hc r).trans hq)⟩ : Fin (m + 1))
    exact ⟨V f, Finset.mem_image_of_mem _ (Finset.mem_univ _), hw⟩

end Langlands.Endoscopy.LieKernel.CartanTruncation
