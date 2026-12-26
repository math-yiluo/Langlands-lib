import Langlands.Endoscopy.Generic.Sl2Weights
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Decomposition via a filtration of the highest vectors -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Module Module.End
namespace Sl2Weights

variable {F : Type} [Field F] [CharZero F] {V : Type} [AddCommGroup V] [Module F V]
  {E H L : Module.End F V}

private theorem commute (hel : E * L - L * E = H) (hhe : H * E - E * H = (2 : F) • E)
    (k : ℕ) (x : V) :
    (E ^ (k + 1)) (L x) = L ((E ^ (k + 1)) x) +
      ((k : F) + 1) • (H ((E ^ k) x) - (k : F) • (E ^ k) x) := by
  have h₁ (y : V) : E (L y) = L (E y) + H y := by
    rw [← hel, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, add_sub_cancel]
  have h₂ (y : V) : E (H y) = H (E y) - (2 : F) • E y := by
    have h : H (E y) - E (H y) = (2 : F) • E y := DFunLike.congr_fun hhe y
    rw [← h, sub_sub_cancel]
  induction k with
  | zero => simpa using h₁ x
  | succ k ih =>
    rw [pow_succ' E (k + 1), Module.End.mul_apply, ih, map_add, map_smul, map_sub,
      map_smul, h₁, h₂, pow_succ' E k, Module.End.mul_apply, Nat.cast_succ]
    module

private def high (E H : Module.End F V) (k : ℕ) : Submodule F V :=
  ⨆ j : ℕ, ⨆ _ : k ≤ j, LinearMap.ker E ⊓ H.eigenspace (j : F)

omit [CharZero F] in
private theorem le_high (E H : Module.End F V) {k j : ℕ} (h : k ≤ j) :
    LinearMap.ker E ⊓ H.eigenspace (j : F) ≤ high E H k :=
  le_iSup_of_le j (le_iSup_of_le h le_rfl)

private theorem shift (E H : Module.End F V) (k : ℕ) :
    high E H (k + 1) ≤ (high E H k).map (H - (k : F) • 1) := by
  refine iSup_le fun j => iSup_le fun h x hx => ?_
  have hx' : x ∈ high E H k :=
    le_high E H (show k ≤ j by omega) hx
  have hne : (j : F) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show j ≠ k by omega))
  refine ⟨((j : F) - k)⁻¹ • x, Submodule.smul_mem _ _ hx', ?_⟩
  rw [map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    mem_eigenspace_iff.mp hx.2, ← sub_smul, inv_smul_smul₀ hne]

private theorem filtration (hel : E * L - L * E = H) (hhe : H * E - E * H = (2 : F) • E)
    (he : IsNilpotent E) (k : ℕ) :
    LinearMap.ker E ⊓ LinearMap.range (E ^ k) ≤ high E H k := by
  obtain ⟨n, hn⟩ := he
  refine Nat.decreasingInduction' (P := fun i =>
    LinearMap.ker E ⊓ LinearMap.range (E ^ i) ≤ high E H i) ?_
    (show k ≤ max k n from le_max_left _ _) ?_
  · intro i _ _ ih x hx
    have hx0 := LinearMap.mem_ker.mp hx.1
    obtain ⟨v,hv⟩ := hx.2
    have h1 : (E ^ (i + 1)) v = 0 := by rw [pow_succ', Module.End.mul_apply, hv, hx0]
    have hi : (i : F) + 1 ≠ 0 := by exact_mod_cast i.succ_ne_zero
    have hm : H x - (i : F) • x ∈ high E H (i + 1) := by
      apply ih
      constructor
      · change E (H x - (i : F) • x) = 0
        rw [map_sub, map_smul, hx0, smul_zero, sub_zero]
        have h := DFunLike.congr_fun hhe x
        simpa [LinearMap.sub_apply, Module.End.mul_apply, hx0] using h
      · refine ⟨((i : F) + 1)⁻¹ • L v, ?_⟩
        rw [map_smul, commute hel hhe, h1, hv, map_zero, zero_add, inv_smul_smul₀ hi]
    obtain ⟨y, hy, heq⟩ := shift E H i hm
    suffices x - y ∈ high E H i by simpa using Submodule.add_mem _ this hy
    refine le_high E H (le_refl i) ?_
    rw [Submodule.mem_inf]
    constructor
    · suffices high E H i ≤ LinearMap.ker E from (LinearMap.ker E).sub_mem hx.1 (this hy)
      exact iSup_le fun _ => iSup_le fun _ => inf_le_left
    · rw [mem_eigenspace_iff, map_sub, smul_sub]
      change H y - (i : F) • y = H x - (i : F) • x at heq
      rw [sub_eq_iff_eq_add.mp heq]
      module
  · rw [pow_eq_zero_of_le (le_max_right k n) hn, LinearMap.range_zero, inf_bot_eq]
    exact bot_le

/-- The highest vectors are contained in the nonnegative weight spaces. -/
theorem ker_le (hel : E * L - L * E = H) (hhe : H * E - E * H = (2 : F) • E)
    (he : IsNilpotent E) :
    LinearMap.ker E ≤ ⨆ n : ℕ, H.eigenspace ((n : ℤ) : F) := by
  have hker : LinearMap.ker E ≤ high E H 0 := by
    simpa [Module.End.one_eq_id] using filtration hel hhe he 0
  refine hker.trans (iSup_le fun n => iSup_le fun _ => le_iSup_of_le n ?_)
  rw [Int.cast_natCast]
  exact inf_le_right

omit [CharZero F] in
theorem raise (hhe : H * E - E * H = (2 : F) • E) (j : ℤ) {x : V}
    (hx : x ∈ H.eigenspace (j : F)) : E x ∈ H.eigenspace ((↑(j + 2) : F)) := by
  have h : H (E x) - E (H x) = (2 : F) • E x := DFunLike.congr_fun hhe x
  rw [mem_eigenspace_iff, sub_eq_iff_eq_add.mp h, mem_eigenspace_iff.mp hx, map_smul,
    Int.cast_add, Int.cast_ofNat, add_smul, add_comm]

omit [CharZero F] in
theorem lower (hhl : H * L - L * H = -((2 : F) • L)) (j : ℤ) {x : V}
    (hx : x ∈ H.eigenspace (j : F)) : L x ∈ H.eigenspace ((↑(j - 2) : F)) := by
  have h : H (L x) - L (H x) = -((2 : F) • L x) := DFunLike.congr_fun hhl x
  rw [mem_eigenspace_iff, sub_eq_iff_eq_add.mp h, mem_eigenspace_iff.mp hx, map_smul,
    Int.cast_sub, Int.cast_ofNat, sub_smul, sub_eq_add_neg, add_comm]

private def total (H : Module.End F V) : Submodule F V := ⨆ j : ℤ, H.eigenspace (j : F)

private theorem lift_high (hel : E * L - L * E = H) (hhe : H * E - E * H = (2 : F) • E)
    (hhl : H * L - L * H = -((2 : F) • L)) (k : ℕ) :
    high E H k ≤ (total H).map (E ^ k) := by
  have hmap : (total H).map L ≤ total H := by
    rw [total, Submodule.map_iSup]
    refine iSup_le fun j => le_iSup_of_le (j - 2) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact lower hhl j hx
  induction k with
  | zero =>
    rw [pow_zero, Module.End.one_eq_id, Submodule.map_id]
    refine iSup_le fun j => iSup_le fun _ => le_iSup_of_le (j : ℤ) ?_
    rw [Int.cast_natCast]
    exact inf_le_right
  | succ k ih =>
    refine iSup_le fun j => iSup_le fun hj x hx => ?_
    obtain ⟨v, hv, hxv⟩ := ih (le_high E H (show k ≤ j by omega) hx)
    have h0 : (E ^ (k + 1)) v = 0 := by
      rw [pow_succ', Module.End.mul_apply, hxv, LinearMap.mem_ker.mp hx.1]
    have hc : (k : F) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
    have hd : (j : F) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show j ≠ k by omega))
    refine ⟨((j : F) - k)⁻¹ • ((k : F) + 1)⁻¹ • L v,
      Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hmap ⟨v, hv, rfl⟩)), ?_⟩
    rw [map_smul, map_smul, commute hel hhe, h0, hxv, map_zero, zero_add,
      mem_eigenspace_iff.mp hx.2, ← sub_smul, inv_smul_smul₀ hc, inv_smul_smul₀ hd]

private theorem span (hel : E * L - L * E = H) (hhe : H * E - E * H = (2 : F) • E)
    (hhl : H * L - L * H = -((2 : F) • L)) (he : IsNilpotent E) : total H = ⊤ := by
  have h (k : ℕ) : LinearMap.ker (E ^ k) ≤ total H := by
    induction k with
    | zero => rw [pow_zero, Module.End.one_eq_id, LinearMap.ker_id]; exact bot_le
    | succ k ih =>
      intro x hx
      rw [LinearMap.mem_ker, pow_succ', Module.End.mul_apply] at hx
      obtain ⟨y, hy, heq⟩ := lift_high hel hhe hhl k
        (filtration hel hhe he k (show (E ^ k) x ∈ LinearMap.ker E ⊓ LinearMap.range (E ^ k)
          from ⟨hx, x, rfl⟩))
      have hsub : x - y ∈ total H := ih (by rw [LinearMap.mem_ker, map_sub, heq, sub_self])
      simpa using (total H).add_mem hsub hy
  obtain ⟨k, hk⟩ := he
  exact top_unique (by simpa [hk] using h k)

omit [CharZero F] in
private theorem raise_pow (hhe : H * E - E * H = (2 : F) • E) (k : ℕ) (j : ℤ) {x : V}
    (hx : x ∈ H.eigenspace (j : F)) :
    H ((E ^ k) x) = ((j : F) + 2 * k) • (E ^ k) x := by
  induction k with
  | zero => simpa using mem_eigenspace_iff.mp hx
  | succ k ih =>
    have h : H (E ((E ^ k) x)) - E (H ((E ^ k) x)) = (2 : F) • E ((E ^ k) x) :=
      DFunLike.congr_fun hhe _
    rw [pow_succ', Module.End.mul_apply, sub_eq_iff_eq_add.mp h, ih, map_smul, Nat.cast_succ]
    module

private theorem positive (hel : E * L - L * E = H) (hhe : H * E - E * H = (2 : F) • E)
    (hhl : H * L - L * H = -((2 : F) • L)) (he : IsNilpotent E)
    (j : ℤ) (hj : 0 < j) : H.eigenspace (j : F) ≤ (H.eigenspace ((↑(j - 2) : F))).map E := by
  have h (k : ℕ) (x : V) (hx : x ∈ H.eigenspace (j : F)) (hz : (E ^ k) x = 0) :
      x ∈ (H.eigenspace ((↑(j - 2) : F))).map E := by
    induction k generalizing x with
    | zero =>
      rw [pow_zero, Module.End.one_apply] at hz
      exact hz.symm ▸ Submodule.zero_mem _
    | succ k ih =>
      have hc : (k : F) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
      have hd : (j : F) + k ≠ 0 := by
        exact_mod_cast (show j + (k : ℤ) ≠ 0 by omega)
      let v := ((j : F) + k)⁻¹ • ((k : F) + 1)⁻¹ • L x
      have hv : v ∈ H.eigenspace ((↑(j - 2) : F)) :=
        Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (lower hhl j hx))
      have hv' : E v ∈ H.eigenspace (j : F) := by simpa only [sub_add_cancel] using raise hhe _ hv
      have hvk : (E ^ k) (E v) = (E ^ k) x := by
        rw [← Module.End.mul_apply, ← pow_succ]
        unfold v
        rw [map_smul, map_smul, commute hel hhe, hz, map_zero, zero_add, raise_pow hhe k j hx,
          ← sub_smul, show (j : F) + 2 * k - k = (j : F) + k by ring,
          inv_smul_smul₀ hc, inv_smul_smul₀ hd]
      have hr := ih (x - E v) (Submodule.sub_mem _ hx hv') (by rw [map_sub, hvk, sub_self])
      simpa using Submodule.add_mem _ hr (show E v ∈ (H.eigenspace ((↑(j - 2) : F))).map E
        from ⟨v, hv, rfl⟩)
  obtain ⟨k, hk⟩ := he
  exact fun x hx => h k x hx (by rw [hk]; rfl)

/-- A highest vector in the image has strictly positive weights. -/
theorem ker_inf_range_le (hel : E * L - L * E = H) (hhe : H * E - E * H = (2 : F) • E)
    (he : IsNilpotent E) :
    LinearMap.ker E ⊓ LinearMap.range E ≤ ⨆ n : ℕ, H.eigenspace ((1 + (n : ℤ) : ℤ) : F) := by
  have h := filtration hel hhe he 1
  rw [pow_one] at h
  refine h.trans (iSup_le fun n => iSup_le fun hn => le_iSup_of_le (n - 1) ?_)
  rw [show (1 : ℤ) + ((n - 1 : ℕ) : ℤ) = n by omega, Int.cast_natCast]
  exact inf_le_right

end Sl2Weights
open Sl2Weights

/-- Separate the highest vectors by weight, then lift through the
successive kernels of powers of the raising operator. -/
theorem sl2Weights : Sl2WeightsStatement := by
  intro F _ _ V _ _ E H L he hel hhe hhl W
  have hi : iSupIndep W := H.eigenspaces_iSupIndep.comp (Int.cast_injective (α := F))
  refine ⟨Sl2Weights.span hel hhe hhl he, hi, ?_, ?_⟩
  · intro j hj
    refine (hi j).mono_right ((ker_le hel hhe he).trans (iSup_le fun n => ?_))
    exact le_iSup_of_le (n : ℤ) (le_iSup_of_le (show (n : ℤ) ≠ j by omega) le_rfl)
  · intro j hj
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact raise hhe j hx
    · simpa only [W, add_sub_cancel_right] using
        Sl2Weights.positive hel hhe hhl he (j + 2) (by omega)

end Langlands.Endoscopy.Generic
