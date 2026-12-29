import Langlands.Endoscopy.LieTrace.IntegralSl2Weights
import Langlands.Algebra.Sl2NormalWeights

/-! # Integral weights by removing the longest strings -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open Module Langlands.Algebra
universe u v

namespace Sl2Weights
variable {k : Type u} [Field k] [CharZero k] {V : Type v} [AddCommGroup V] [Module k V]
  {E B H : End k V}

/-- Each nonzero raising power is an eigenvector of the commutator with `H`. -/
theorem raise_nilpotent [FiniteDimensional k V] (hHE : H * E = E * H + (2 : k) • E) :
    IsNilpotent E := by
  let T : End k (End k V) := LinearMap.mulLeft k H - LinearMap.mulRight k H
  have hi : Function.Injective (fun n : ℕ => 2 * (n : k)) := by
    intro m n he
    exact Nat.cast_injective (R := k) (mul_left_cancel₀ (by norm_num : (2 : k) ≠ 0) he)
  by_contra hn
  refine (Set.infinite_range_of_injective hi) (T.finite_hasEigenvalue.subset ?_)
  rintro _ ⟨n, rfl⟩
  have he : T.HasEigenvector (2 * (n : k)) (E ^ n) := by
    refine ⟨End.mem_eigenspace_iff.mpr ?_, fun h => hn ⟨n, h⟩⟩
    change H * E ^ n - E ^ n * H = _
    rw [sl2Cartan_mul_raise_pow hHE, mul_add, mul_smul_comm, mul_one, add_sub_cancel_left]
  exact End.hasEigenvalue_of_hasEigenvector he

omit [CharZero k] in
private theorem reverse_rel (h : E * B = B * E + H) : B * E = E * B + -H := by
  rw [h, add_neg_cancel_right]

omit [CharZero k] in
private theorem reverse_shift (h : H * B = B * H - (2 : k) • B) :
    (-H) * B = B * (-H) + (2 : k) • B := by
  rw [neg_mul, mul_neg, h]
  abel

omit [CharZero k] in
private theorem reverse_lower (h : H * E = E * H + (2 : k) • E) :
    (-H) * E = E * (-H) - (2 : k) • E := by
  rw [neg_mul, mul_neg, h]
  abel

private theorem top_weight (hEB : E * B = B * E + H) (hHE : H * E = E * H + (2 : k) • E)
    {n : ℕ} (he : E ^ (n+1) = 0) (x : V) : H ((E ^ n) x) = (n : k) • (E ^ n) x := by
  have h := LinearMap.congr_fun (pow_succ_mul_eq_of_sl2_pair hEB hHE n) x
  rw [he, zero_mul, mul_zero, zero_add, LinearMap.zero_apply, LinearMap.smul_apply,
    End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply] at h
  exact sub_eq_zero.mp ((smul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero n))

private theorem lower_weight (hHB : H * B = B * H - (2 : k) • B) {x : V} {a : k}
    (hx : H x = a • x) (i : ℕ) : H ((B ^ i) x) = (a - 2 * (i : k)) • (B ^ i) x := by
  have h := LinearMap.congr_fun (sl2Cartan_mul_raise_pow (reverse_shift hHB) i) x
  simp only [End.mul_apply, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
    End.one_apply, hx, map_add, map_neg, map_smul] at h
  rw [sub_smul]
  exact neg_injective (by rw [h]; abel)

private theorem top_cycle (hEB : E * B = B * E + H) (hHE : H * E = E * H + (2 : k) • E)
    (hHB : H * B = B * H - (2 : k) • B) {n : ℕ} (he : E ^ (n+1) = 0) :
    ∀ i ≤ n, ∃ c : k, c ≠ 0 ∧ ∀ x : V, (E ^ i) ((B ^ i) ((E ^ n) x)) = c • (E ^ n) x := by
  intro i hi
  induction i with
  | zero => exact ⟨1, one_ne_zero, fun x => by simp⟩
  | succ i ih =>
    obtain ⟨c, hc, ih⟩ := ih (by omega)
    have hn : (i : k) ≠ (n : k) := by exact_mod_cast (show i ≠ n by omega)
    refine ⟨((i : k) + 1) * ((n : k) - i) * c,
      mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero i) (sub_ne_zero.mpr hn.symm)) hc, ?_⟩
    intro x
    let y := (E ^ n) x
    have hy : E y = 0 := by rw [show E y = (E ^ (n + 1)) x by rw [pow_succ']; rfl, he]; rfl
    have hl := lower_weight hHB (top_weight hEB hHE he x) i
    have hr := LinearMap.congr_fun
      (pow_succ_mul_eq_of_sl2_pair (reverse_rel hEB) (reverse_shift hHB) i) y
    simp only [End.mul_apply, hy, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.neg_apply, End.one_apply] at hr
    have hstep : E ((B ^ (i+1)) y) = (((i : k) + 1) * ((n : k) - i)) • (B ^ i) y := by
      rw [eq_neg_of_add_eq_zero_left hr.symm]
      change H ((B ^ i) y) = _ at hl
      rw [hl]
      dsimp [y]
      module
    rw [pow_succ E, End.mul_apply, hstep, map_smul, show (E ^ i) ((B ^ i) y) = _ from ih x,
      smul_smul]

/-- The common kernel of all tests for the longest strings. -/
private def shorter (E B : End k V) (n : ℕ) : Submodule k V where
  carrier := {x | ∀ i : ℕ, (E ^ n) ((B ^ i) x) = 0}
  zero_mem' := fun i => by simp
  add_mem' := by
    intro x y hx hy i
    rw [map_add, map_add, hx i, hy i, zero_add]
  smul_mem' := by
    intro a x hx i
    rw [map_smul, map_smul, hx i, smul_zero]

omit [CharZero k] in
private theorem shorter_lower (n : ℕ) (x : V) (hx : x ∈ shorter E B n) : B x ∈ shorter E B n := by
  intro i
  simpa only [pow_succ, End.mul_apply] using hx (i+1)

private theorem shorter_raise (hEB : E * B = B * E + H) (hHE : H * E = E * H + (2 : k) • E)
    (hHB : H * B = B * H - (2 : k) • B) {n : ℕ} (he : E ^ (n+1) = 0)
    (x : V) (hx : x ∈ shorter E B n) : E x ∈ shorter E B n := by
  have hkill (y : V) : (E ^ n) (E y) = 0 := by rw [← End.mul_apply, ← pow_succ, he]; rfl
  intro i
  cases i with
  | zero => simpa using hkill x
  | succ i =>
    have h := LinearMap.congr_fun (sl2Cartan_mul_raise_pow hHE n) ((B ^ i) x)
    simp only [End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, End.one_apply,
      map_add, map_smul, hx i, map_zero, smul_zero, add_zero] at h
    rw [show (B ^ (i+1)) (E x) = (B ^ (i+1) * E) x from rfl, pow_succ_mul_eq_of_sl2_pair (reverse_rel hEB) (reverse_shift hHB)]
    simp only [LinearMap.add_apply, End.mul_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.neg_apply, End.one_apply, map_add, map_smul, map_sub, map_neg, hkill, hx i,
      ← h, neg_zero, smul_zero, sub_zero, add_zero]

private theorem shorter_lower_pow (hEB : E * B = B * E + H) (hHE : H * E = E * H + (2 : k) • E)
    (hHB : H * B = B * H - (2 : k) • B) {n : ℕ} (hb : B ^ (n+1) = 0)
    (x : V) (hx : x ∈ shorter E B n) : (B ^ n) x = 0 := by
  obtain ⟨c, hc, h⟩ := top_cycle (reverse_rel hEB) (reverse_shift hHB) (reverse_lower hHE) hb n le_rfl
  exact (smul_eq_zero.mp (by rw [← h x, hx n, map_zero] : c • (B ^ n) x = 0)).resolve_left hc

private theorem span_of_shorter (hEB : E * B = B * E + H) (hHE : H * E = E * H + (2 : k) • E)
    (hHB : H * B = B * H - (2 : k) • B) {n : ℕ} (he : E ^ (n+1) = 0) (hb : B ^ (n+1) = 0)
    (hS : shorter E B n ≤ ⨆ m : ℤ, H.eigenspace (m : k)) :
    (⨆ m : ℤ, H.eigenspace (m : k)) = ⊤ := by
  let U := ⨆ m : ℤ, H.eigenspace (m : k)
  obtain ⟨c, hc, hcycle⟩ := top_cycle hEB hHE hHB he n le_rfl
  have aux (j : ℕ) (hj : j ≤ n + 1) (x : V) (hx : ∀ i ≥ j, (E ^ n) ((B ^ i) x) = 0) : x ∈ U := by
    induction j generalizing x with
    | zero => exact hS (show x ∈ shorter E B n from fun i => hx i (Nat.zero_le _))
    | succ j ih =>
      let y := (E ^ n) ((B ^ j) x)
      let t := c⁻¹ • (B ^ (n-j)) y
      have ht : t ∈ U := by
        apply U.smul_mem
        refine (le_iSup (fun m : ℤ => H.eigenspace (m : k)) ((n : ℤ) - 2 * (↑(n-j : ℕ)))) ?_
        rw [End.mem_eigenspace_iff]
        push_cast
        exact lower_weight hHB (top_weight hEB hHE he ((B ^ j) x)) _
      have hxt : x - t ∈ U := by
        apply ih (by omega)
        intro i hi
        rw [map_sub, map_sub, sub_eq_zero]
        dsimp only [t]
        rw [map_smul, show (B ^ i) ((B ^ (n-j)) y) = (B ^ i * B ^ (n-j)) y from rfl,
          ← pow_add, map_smul]
        by_cases hij : i = j
        · subst i
          rw [show j + (n-j) = n by omega, show (E ^ n) ((B ^ n) y) = c • y from hcycle _,
            inv_smul_smul₀ hc]
        · rw [pow_eq_zero_of_le (show n + 1 ≤ i + (n-j) by omega) hb,
            LinearMap.zero_apply, map_zero, smul_zero, hx i (by omega)]
      simpa only [sub_add_cancel] using U.add_mem hxt ht
  apply top_unique
  intro x _
  apply aux (n+1) le_rfl
  intro i hi
  rw [pow_eq_zero_of_le hi hb, LinearMap.zero_apply, map_zero]

omit [CharZero k] in
/-- Eigenvectors on an invariant subspace give eigenvectors on the ambient space. -/
theorem subspace_le_weights {S : Submodule k V} (hH : ∀ x ∈ S, H x ∈ S)
    (hw : (⨆ m : ℤ, End.eigenspace (H.restrict hH) (m : k)) = ⊤) :
    S ≤ ⨆ m : ℤ, H.eigenspace (m : k) := by
  intro x hx
  let U := ⨆ m : ℤ, H.eigenspace (m : k)
  have hm : (⟨x, hx⟩ : S) ∈ ⨆ m : ℤ, End.eigenspace (H.restrict hH) (m : k) := by
    rw [hw]; trivial
  refine Submodule.iSup_induction _ (motive := fun y : S => (y : V) ∈ U) hm ?_ U.zero_mem
    (fun _ _ => U.add_mem)
  intro i y hy
  refine (le_iSup (fun m : ℤ => H.eigenspace (m : k)) i) (End.mem_eigenspace_iff.mpr ?_)
  exact congrArg Subtype.val (End.mem_eigenspace_iff.mp hy)

private theorem span_bounded (k : Type u) [Field k] [CharZero k] (r : ℕ) :
    ∀ {V : Type v} [AddCommGroup V] [Module k V] (E B H : End k V),
      E * B = B * E + H → H * E = E * H + (2 : k) • E → H * B = B * H - (2 : k) • B →
      E ^ r = 0 → B ^ r = 0 → (⨆ m : ℤ, H.eigenspace (m : k)) = ⊤ := by
  induction r with
  | zero =>
    intro V _ _ E B H _ _ _ he _
    apply top_unique
    intro x _
    have hx : x = 0 := by simpa using LinearMap.congr_fun he x
    rw [hx]
    exact Submodule.zero_mem _
  | succ n ih =>
    intro V _ _ E B H hEB hHE hHB he hb
    refine span_of_shorter hEB hHE hHB he hb ?_
    let S := shorter E B n
    have heS : ∀ x ∈ S, E x ∈ S := shorter_raise hEB hHE hHB he
    have hbS : ∀ x ∈ S, B x ∈ S := shorter_lower n
    have hhS : ∀ x ∈ S, H x ∈ S := by
      intro x hx
      rw [show H = E * B - B * E by rw [hEB, add_sub_cancel_left]]
      exact S.sub_mem (heS _ (hbS x hx)) (hbS _ (heS x hx))
    refine subspace_le_weights hhS (ih (E.restrict heS) (B.restrict hbS) (H.restrict hhS)
      ?_ ?_ ?_ ?_ ?_)
    · exact LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun hEB x.val)
    · exact LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun hHE x.val)
    · exact LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun hHB x.val)
    · rw [End.pow_restrict]
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (E ^ n) (x : V) = 0
      simpa using x.property 0
    · rw [End.pow_restrict]
      exact LinearMap.ext fun x => Subtype.ext (shorter_lower_pow hEB hHE hHB hb x.val x.property)

end Sl2Weights
open Sl2Weights

/-- The two nilpotence bounds give a common bound for the string induction. -/
theorem integralSl2Weights : IntegralSl2WeightsStatement.{u,v} := by
  intro k _ _ V _ _ _ E B H hEB hHE hHB
  obtain ⟨m, hm⟩ := raise_nilpotent hHE
  obtain ⟨n, hn⟩ := raise_nilpotent (reverse_shift hHB)
  exact span_bounded k (max m n) E B H hEB hHE hHB
    (pow_eq_zero_of_le (le_max_left _ _) hm) (pow_eq_zero_of_le (le_max_right _ _) hn)

end Langlands.Endoscopy.LieTrace
