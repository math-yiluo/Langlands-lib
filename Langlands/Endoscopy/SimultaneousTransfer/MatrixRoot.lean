import Langlands.Endoscopy.SimultaneousTransfer.MatrixRecovery
import Mathlib.Algebra.Ring.GeomSum
import Batteries.Tactic.OpenPrivate

/-! # Uniform control of conjugates from a power near the identity -/
noncomputable section
open Matrix Topology Filter MulOpposite
namespace Langlands.Endoscopy.SimultaneousTransfer.RegularSlice.MatrixRecovery
open private Recover Recover.input Recover.scalar Recover.sub Recover.mul
  from Langlands.Endoscopy.SimultaneousTransfer.MatrixRecovery

set_option autoImplicit false
variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
  {n : Type*} [Fintype n] [DecidableEq n] {B : Type*} [TopologicalSpace B]
  {b d e : B → n → K}

/-- The divided difference of the power map, defined also on the diagonal. -/
def powerSlope (m : ℕ) (x y : K) : K := ∑ i ∈ Finset.range m, x ^ i * y ^ (m - 1 - i)

private theorem recover_add (hd : Recover b d) (he : Recover b e) :
    Recover b (fun w i => d w i + e w i) := by
  obtain ⟨P, hp, hp'⟩ := hd
  obtain ⟨Q, hq, hq'⟩ := he
  refine ⟨fun z => P z + Q z, hp.add hq, ?_⟩
  intro w X Y h
  rw [add_mul, hp' w X Y h, hq' w X Y h, ← mul_add, diagonal_add]

private theorem recover_pow (hd : Recover b d) (m : ℕ) :
    Recover b (fun w i => (d w i) ^ m) := by
  induction m with
  | zero => simp only [pow_zero]; exact Recover.scalar continuous_const
  | succ m ih => simp only [pow_succ]; exact Recover.mul ih hd

private theorem recover_slope (hd : Recover b d) (he : Recover b e) (m : ℕ) :
    Recover b (fun w i => powerSlope m (d w i) (e w i)) := by
  unfold powerSlope
  generalize Finset.range m = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Recover.scalar continuous_const
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact recover_add (Recover.mul (recover_pow hd j) (recover_pow he _)) ih

variable [ContinuousInv₀ K]

private theorem inverse_on (hd : Recover b d) (s : Finset n)
    (hc : ∀ i ∈ s, Continuous fun w => d w i) (hn : ∀ w i, i ∈ s → d w i ≠ 0) :
    ∃ r, Recover b r ∧ ∀ w i, i ∈ s → r w i * d w i = 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, Recover.scalar (continuous_const (y := (0 : K))), by simp⟩
  | @insert i s _ ih =>
    obtain ⟨r, hr, hr'⟩ := ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
      (fun w j hj => hn w j (Finset.mem_insert_of_mem hj))
    have hi := Finset.mem_insert_self i s
    have h₁ : Recover b (fun _ _ => 1) := Recover.scalar continuous_const
    have hi' : Recover b (fun w _ => (d w i)⁻¹) :=
      Recover.scalar ((hc i hi).inv₀ fun w => hn w i hi)
    refine ⟨_, recover_add hr (Recover.mul (Recover.sub h₁ (Recover.mul hr hd)) hi'), ?_⟩
    intro w j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [add_mul, mul_assoc, inv_mul_cancel₀ (hn w _ hi), mul_one, add_sub_cancel]
    · rw [hr' w j hj, sub_self, zero_mul, add_zero, hr' w j hj]

private theorem root_on (z : B → n → K) (hz : Continuous z) (m : ℕ)
    (hne : ∀ w i j, powerSlope m (z w i) (z w j) ≠ 0) (s : Finset n) :
    ∃ d, Recover (fun w i => z w i ^ m) d ∧ ∀ w i, i ∈ s → d w i = z w i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, Recover.scalar (continuous_const (y := (0 : K))), by simp⟩
  | @insert i s _ ih =>
    obtain ⟨d, hd, hd'⟩ := ih
    have hc : Recover (fun w j => z w j ^ m) (fun w _ => z w i) :=
      Recover.scalar ((continuous_apply i).comp hz)
    obtain ⟨r, hr, hr'⟩ := inverse_on (recover_slope hd hc m) s (by
      intro j hj
      simp only [hd' _ j hj, powerSlope]
      exact continuous_finsetSum _ fun k _ =>
        (((continuous_apply j).comp hz).pow _).mul (((continuous_apply i).comp hz).pow _)) (by
      intro w j hj
      rw [hd' w j hj]
      exact hne w j i)
    refine ⟨_, recover_add hc (Recover.mul hr (Recover.sub Recover.input (recover_pow hc m))), ?_⟩
    intro w j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [sub_self, mul_zero, add_zero]
    · have he := hr' w j hj
      rw [hd' w j hj, powerSlope] at he
      rw [← geom_sum₂_mul, ← mul_assoc, he, one_mul, add_sub_cancel]

variable [T2Space K] [CharZero K] [LocallyCompactSpace B]

private theorem root_val (A : B → GL n K) (ha : Continuous A) (p : B) (hp : A p = 1)
    {m : ℕ} (hm : 0 < m) {C : Set (GL n K)} (hc : IsCompact C) :
    ∃ D : Set (Matrix n n K), IsCompact D ∧ ∀ᶠ w in 𝓝 p, (A w).val.IsDiag →
      ∀ X : GL n K, X⁻¹ * (A w) ^ m * X ∈ C → (X⁻¹ * A w * X).val ∈ D := by
  let z (w : B) := (A w).val.diag
  have hz : Continuous z := (Units.continuous_val.comp ha).matrix_diag
  have he : ∀ᶠ w in 𝓝 p, ∀ i j, powerSlope m (z w i) (z w j) ≠ 0 := by
    simp only [eventually_all]
    intro i j
    have h : Continuous (fun w => powerSlope m (z w i) (z w j)) :=
      continuous_finsetSum _ fun k _ =>
        (((continuous_apply i).comp hz).pow _).mul (((continuous_apply j).comp hz).pow _)
    apply ((h.continuousAt (x := p)).ne_iff_eventually_ne continuousAt_const).mp
    simp [z, hp, powerSlope, hm.ne']
  obtain ⟨U, hu, hsub, hU⟩ := local_compact_nhds he
  have := isCompact_iff_compactSpace.mp hU
  obtain ⟨d, ⟨P, hP, hPY⟩, hd⟩ := root_on (z ∘ (Subtype.val : U → B))
    (hz.comp continuous_subtype_val) m (fun w => hsub w.property) Finset.univ
  refine ⟨_, (isCompact_univ.prod (hc.image Units.continuous_val)).image hP, ?_⟩
  filter_upwards [hu] with w hw
  intro hw' X hx
  let t : U := ⟨w, hw⟩
  let Y := (X⁻¹).val
  let M := (X⁻¹ * (A w) ^ m * X).val
  refine ⟨(t, M), ⟨Set.mem_univ _, _, hx, rfl⟩, ?_⟩
  have hM : M * Y = Y * diagonal (fun i => ((z ∘ Subtype.val) t i) ^ m) := by
    change (X⁻¹ * (A w) ^ m * X * X⁻¹).val = Y * diagonal ((A w).val.diag ^ m)
    rw [mul_inv_cancel_right, ← diagonal_pow, hw'.diagonal_diag, Units.val_mul, Units.val_pow_eq_pow_val]
  have eq : d t = z w := funext fun i => hd t i (Finset.mem_univ _)
  have hh := hPY t M Y hM
  rw [eq, show diagonal (z w) = _ from hw'.diagonal_diag] at hh
  change P (t, M) = (X⁻¹ * A w).val * X.val
  rw [← show P (t, M) * Y = (X⁻¹ * A w).val from hh, Matrix.mul_assoc,
    show Y * X.val = 1 from X.inv_val, Matrix.mul_one]

/-- Near the identity in a diagonal family, a common compact bound for conjugates
of a positive power gives one for the same conjugates of the original matrices. -/
theorem compact_conj_root (A : B → GL n K) (ha : Continuous A) (p : B) (hp : A p = 1)
    {m : ℕ} (hm : 0 < m) {C : Set (GL n K)} (hc : IsCompact C) :
    ∃ D : Set (GL n K), IsCompact D ∧ ∀ᶠ w in 𝓝 p, (A w).val.IsDiag →
      ((A w)⁻¹).val.IsDiag → ∀ X : GL n K, X⁻¹ * (A w) ^ m * X ∈ C → X⁻¹ * A w * X ∈ D := by
  obtain ⟨S, hS, hs⟩ := root_val A ha p hp hm hc
  obtain ⟨T, hT, ht⟩ := root_val (fun w => (A w)⁻¹) ha.inv p (by simp [hp]) hm
    (hc.image continuous_inv)
  refine ⟨_, Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hS.prod (hT.image opHomeomorph.continuous)), ?_⟩
  filter_upwards [hs, ht] with w hw hw'
  intro h h' X hx
  refine ⟨hw h X hx, _, hw' h' X ⟨_, hx, ?_⟩, ?_⟩
  · simp [mul_assoc]
  · change op (X⁻¹ * (A w)⁻¹ * X).val = op ((X⁻¹ * A w * X)⁻¹).val
    simp [mul_assoc]

omit [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T2Space K] [CharZero K] in
private theorem diag_pow_mul {X Y : GL n K} (hx : X.val.IsDiag) (hy : Y.val.IsDiag) (m : ℕ) :
    ((X ^ m * Y).val).IsDiag := by
  rw [Units.val_mul, Units.val_pow_eq_pow_val, ← hx.diagonal_diag, ← hy.diagonal_diag,
    diagonal_pow, diagonal_mul_diagonal]
  exact isDiag_diagonal _

/-- A fixed diagonal factor can be removed from the power before recovering the root. -/
theorem compact_conj_power_mul (A : B → GL n K) (ha : Continuous A) (p : B) (hp : A p = 1)
    {m : ℕ} (hm : 0 < m) {S : GL n K} (hs : S.val.IsDiag) (hi : (S⁻¹).val.IsDiag)
    {C : Set (GL n K)} (hc : IsCompact C) :
    ∃ D : Set (GL n K), IsCompact D ∧ ∀ᶠ w in 𝓝 p, (A w).val.IsDiag →
      ((A w)⁻¹).val.IsDiag → ∀ X : GL n K, X⁻¹ * ((A w) ^ m * S) * X ∈ C → X⁻¹ * A w * X ∈ D := by
  let f (w : B) := A w ^ m * S
  have he : f p = S := by simp [f, hp]
  obtain ⟨L, hL, hl⟩ := compact_conj f ((ha.pow _).mul continuous_const) p
    (by rw [he]; exact hs) (by rw [he]; exact hi) hc
  obtain ⟨D, hD, hd⟩ := compact_conj_root A ha p hp hm
    ((hc.prod hL).image (continuous_fst.mul continuous_snd.inv))
  refine ⟨D, hD, ?_⟩
  filter_upwards [hl, hd] with w hw hw'
  intro h h' X hx
  have hg : ((f w)⁻¹).val.IsDiag := by
    unfold f
    rw [_root_.mul_inv_rev, ← _root_.inv_pow, Units.val_mul, Units.val_pow_eq_pow_val,
      ← hi.diagonal_diag, ← h'.diagonal_diag, diagonal_pow, diagonal_mul_diagonal]
    exact isDiag_diagonal _
  have hx' := hw (diag_pow_mul h hs m) hg X hx
  rw [he] at hx'
  refine hw' h h' X ⟨(_, _), ⟨hx, hx'⟩, ?_⟩
  change X⁻¹ * ((A w) ^ m * S) * X * (X⁻¹ * S * X)⁻¹ = _
  simp [mul_assoc]

end Langlands.Endoscopy.SimultaneousTransfer.RegularSlice.MatrixRecovery
