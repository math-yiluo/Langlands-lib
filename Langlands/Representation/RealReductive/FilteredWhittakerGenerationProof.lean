import Langlands.Representation.RealReductive.FilteredWhittakerGenerationStatement
import Mathlib.Tactic.Module

/-! # Elimination of the lowering operators in descending order -/

namespace Langlands.RealReductive

universe u

private theorem bracket_mem_of_span {V : Type u} [AddCommGroup V] [Module ℂ V]
    {n : ℕ} {w : Fin n → ℤ} {N : Fin n → Module.End ℂ V} {i j : Fin n}
    (h : N j * N i - N i * N j ∈
      Submodule.span ℂ (N '' {k | j < k ∧ w k = w i + w j}))
    (W : Submodule ℂ V) {v : V} (hv : ∀ k, j < k → w k = w i + w j → N k v ∈ W) :
    N j (N i v) - N i (N j v) ∈ W := by
  change (N j * N i - N i * N j) v ∈ W
  generalize N j * N i - N i * N j = L at h ⊢
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, ⟨hjk, hk⟩, rfl⟩ := hf
    exact hv k hjk hk
  | zero => exact W.zero_mem
  | add _ _ _ _ ha hb => exact W.add_mem ha hb
  | smul c _ _ ha => exact W.smul_mem c ha

private theorem solve_raising {V : Type u} [AddCommGroup V] [Module ℂ V]
    (w : ℤ) (hw : 0 < w) (N T : Module.End ℂ V)
    (F C : ℤ → Submodule ℂ V) (hneg : ∀ m, m < 0 → F m = ⊥)
    (hCF : ∀ m, C m ≤ F m)
    (hN : ∀ m, ∀ v ∈ C m, N v ∈ C (m - w))
    (hT : ∀ m, ∀ v ∈ C m, T v ∈ C (m + w))
    (hTF : ∀ m, ∀ v ∈ F m, T v ∈ F (m + w))
    (hcomm : ∀ m, ∀ v ∈ F m, N (T v) - T (N v) - v ∈ F (m - 1)) :
    ∀ m, ∀ v ∈ C m, ∀ a : ℕ, 0 < a →
      ∃ u ∈ C m, (a : ℂ) • u + T (N u) - v ∈ F (m - 1) := by
  suffices aux : ∀ d : ℕ, ∀ m : ℤ, m < d → ∀ v ∈ C m, ∀ a : ℕ, 0 < a →
      ∃ u ∈ C m, (a : ℂ) • u + T (N u) - v ∈ F (m - 1) by
    intro m
    exact aux (m + 1).toNat m (by omega)
  intro d
  induction d with
  | zero =>
    intro m hm v hv a _
    have hv' := hCF m hv
    rw [hneg m (by omega), Submodule.mem_bot] at hv'
    subst v
    exact ⟨0, (C m).zero_mem, by simp⟩
  | succ d ih =>
    intro m hm v hv a ha
    obtain ⟨y, hy, herr⟩ := ih (m - w) (by omega) _ (hN m v hv) (a + 1) (by omega)
    have he := (F (m - w - 1)).add_mem herr (hcomm _ y (hCF _ hy))
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul] at he
    have he' : (a : ℂ) • y + N (T y) - N v ∈ F (m - w - 1) := by
      convert he using 1
      module
    have het := hTF _ _ he'
    rw [show m - w - 1 + w = m - 1 by omega, map_sub, map_add, map_smul] at het
    have hty := hT _ _ hy
    rw [sub_add_cancel] at hty
    have ha' : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    refine ⟨(a : ℂ)⁻¹ • (v - T y), (C m).smul_mem _ ((C m).sub_mem hv hty), ?_⟩
    rw [smul_inv_smul₀ ha', map_smul, map_smul, map_sub, map_sub]
    have hz := (F (m - 1)).smul_mem (-(a : ℂ)⁻¹) het
    rw [neg_smul, smul_sub, smul_add, inv_smul_smul₀ ha'] at hz
    convert hz using 1
    module

set_option maxHeartbeats 800000 in
/-- Each degree is obtained from the bottom by applying raising operators. -/
theorem filteredWhittakerGeneration : FilteredWhittakerGeneration.{u} := by
  intro V _ _ n w N T F S hw hneg hdetect hN hT hbr hcomm hzero hstable
  -- At cutoff r the leading components for indices at least r vanish.
  let C (r : ℕ) (m : ℤ) : Submodule ℂ V :=
    F m ⊓ ⨅ (j : Fin n) (_ : r ≤ j.val), (F (m - w j - 1)).comap (N j)
  have mem (r : ℕ) (m : ℤ) (v : V) :
      v ∈ C r m ↔ v ∈ F m ∧ ∀ j : Fin n, r ≤ j.val → N j v ∈ F (m - w j - 1) := by
    simp only [C, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap]
  have sub (r m) : C r m ≤ F m := inf_le_left
  have lower (i : Fin n) (m : ℤ) (v : V) (hv : v ∈ C (i.val + 1) m) :
      N i v ∈ C (i.val + 1) (m - w i) := by
    obtain ⟨hv, hx⟩ := (mem _ _ _).mp hv
    refine (mem _ _ _).mpr ⟨hN i _ _ hv, fun j hj => ?_⟩
    have hb := bracket_mem_of_span (hbr i j hj) (F (m - w i - w j - 1)) (v := v)
      (fun k hjk hk => by
        rw [show m - w i - w j - 1 = m - w k - 1 by omega]
        exact hx k (by omega))
    have ha := hN i _ _ (hx j hj)
    rw [show m - w j - 1 - w i = m - w i - w j - 1 by omega] at ha
    simpa only [sub_add_cancel] using (F _).add_mem hb ha
  have raise (i : Fin n) (m : ℤ) (v : V) (hv : v ∈ C (i.val + 1) m) :
      T i v ∈ C (i.val + 1) (m + w i) := by
    obtain ⟨hv, hx⟩ := (mem _ _ _).mp hv
    refine (mem _ _ _).mpr ⟨hT i _ _ hv, fun j hj => ?_⟩
    have hij : i < j := hj
    have hb := hcomm i j hij.le m v hv
    rw [ite_eq_right hij.ne, sub_zero] at hb
    have ha := hT i _ _ (hx j hj)
    rw [show m - w j - 1 + w i = m + w i - w j - 1 by omega] at ha
    simpa only [sub_add_cancel] using (F _).add_mem hb ha
  have step (i : Fin n) (m : ℤ) (hsmall : F (m - w i) ≤ S)
      (h : C i.val m ≤ S) : C (i.val + 1) m ≤ S := by
    intro v hv
    have diag (p : ℤ) (x : V) (hx : x ∈ F p) :
        N i (T i x) - T i (N i x) - x ∈ F (p - 1) := by
      simpa using hcomm i i le_rfl p x hx
    obtain ⟨u, hu, he⟩ := solve_raising (w i) (hw i) (N i) (T i) F (C (i.val + 1))
      hneg (sub _) (lower i) (raise i) (hT i) diag _ _ (lower i m v hv) 1 one_pos
    rw [Nat.cast_one, one_smul] at he
    have hu' := sub _ _ hu
    have htu := raise i _ _ hu
    rw [sub_add_cancel] at htu
    have hdiff := (mem _ _ _).mp ((C (i.val + 1) m).sub_mem hv htu)
    have hz : v - T i u ∈ C i.val m := by
      refine (mem _ _ _).mpr ⟨hdiff.1, fun j hj => ?_⟩
      rcases eq_or_lt_of_le (show i ≤ j from hj) with rfl | hij
      · rw [map_sub]
        convert (F _).neg_mem ((F _).add_mem he (diag _ u hu')) using 1
        module
      · exact hdiff.2 j hij
    simpa only [sub_add_cancel] using S.add_mem (h hz) (hstable i _ (hsmall hu'))
  suffices aux : ∀ d : ℕ, ∀ m : ℤ, m ≤ d → F m ≤ S by
    exact fun m => aux m.toNat m (by omega)
  intro d
  induction d with
  | zero =>
    intro m hm
    by_cases h : m < 0
    · rw [hneg m h]
      exact bot_le
    · rwa [show m = 0 by omega]
  | succ d ih =>
    intro m hm
    by_cases h : m ≤ d
    · exact ih m h
    have cut (r : ℕ) (hr : r ≤ n) : C r m ≤ S := by
      induction r with
      | zero =>
        intro v hv
        obtain ⟨hv, hx⟩ := (mem _ _ _).mp hv
        exact ih (m - 1) (by omega) (hdetect m (by omega) v hv (fun i => hx i (Nat.zero_le _)))
      | succ r ihr =>
        let i : Fin n := ⟨r, hr⟩
        exact step i m (ih _ (by have := hw i; omega)) (ihr (by omega))
    intro v hv
    exact cut n le_rfl ((mem n m v).mpr ⟨hv, fun j hj => (j.isLt.not_ge hj).elim⟩)

end Langlands.RealReductive
