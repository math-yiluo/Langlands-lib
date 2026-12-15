import Langlands.Representation.RealReductive.CartanGalleryProductStatement
import Langlands.Representation.RealReductive.CartanWallSwitchProof

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

private theorem gallery_telescope {n : ℕ} (Q : ℕ → ℝ) (z m : Fin n → ℝ)
    (step : ∀ i : Fin n, Q (i.val + 1) * (z i) ^ 2 = (m i) ^ 2 * Q i.val) :
    Q n * (∏ i, z i) ^ 2 = Q 0 * (∏ i, m i) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := ih (fun i => z i.castSucc) (fun i => m i.castSucc) (fun i => step i.castSucc)
    have hs : Q (n + 1) * z (Fin.last n) ^ 2 = m (Fin.last n) ^ 2 * Q n := step (Fin.last n)
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc m, mul_pow, mul_pow]
    calc
      _ = Q (n + 1) * z (Fin.last n) ^ 2 * (∏ i : Fin n, z i.castSucc) ^ 2 := by ring
      _ = m (Fin.last n) ^ 2 * (Q n * (∏ i : Fin n, z i.castSucc) ^ 2) := by rw [hs, mul_assoc]
      _ = _ := by rw [he]; ring

namespace RealReductiveGroup.CartanRootFrame.Gallery

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {B : R.CartanRootFrame h} {f : Module.Dual ℝ (h →ₗ[ℝ] ℂ)} (W : B.Gallery f)
  (T : Module.End ℂ R.complexLieAlgebra)

local notation "L" => R.complexLieAlgebra

private noncomputable def large (s : ℂ) : Bool := decide (1 < ‖s‖)

private theorem large_iff (s : ℂ) : large s = true ↔ 1 < ‖s‖ := by simp [large]

private theorem large_ne (s : ℂ) (hs : large s = true) : s ≠ 0 := by
  rintro rfl
  norm_num [large] at hs

private noncomputable def iterate : ℕ → Module.End ℂ L
  | 0 => T
  | k + 1 =>
    if hk : k < W.n then
      let q := W.triple ⟨k, hk⟩
      let S := iterate k
      q.switch (large (q.parameter S)) (q.parameter S) * S
    else T

private noncomputable def s (i : Fin W.n) := (W.triple i).parameter (W.iterate T i.val)

private noncomputable def z (i : Fin W.n) :=
  B.b.repr (W.iterate T i.val (B.b (W.order i).val)) (W.order i).val

private theorem iterate_step (i : Fin W.n) : W.iterate T (i.val+1) =
    (W.triple i).switch (large (W.s T i)) (W.s T i) * W.iterate T i.val := by
  rw [iterate, dite_eq_left i.isLt]
  rfl

private theorem iterate_properties (hh : R.IsThetaStableCartan h)
    (hl : ∀ X Y, T ⁅X, Y⁆ = ⁅T X, T Y⁆) (ht : B.FixesModuloPositive f T) :
    ∀ k ≤ W.n, (∀ X Y, W.iterate T k ⁅X, Y⁆ = ⁅W.iterate T k X, W.iterate T k Y⁆) ∧
      B.FixesModuloPositive (W.chamber k) (W.iterate T k) := by
  intro k hk
  induction k with
  | zero => rw [iterate, W.start]; exact ⟨hl, ht⟩
  | succ k ih =>
    let i : Fin W.n := ⟨k, hk⟩
    obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hk)
    have hstep := cartanWallSwitch R h hh B _ (W.triple i) _ _ _ (W.crosses i)
      (W.iterate T k) h1 h2
    obtain ⟨h3, h4, _⟩ := hstep.2.2.2 _ (large_ne _)
    rw [show W.iterate T (k+1) = _ from W.iterate_step T i]
    exact ⟨h3, h4⟩

private theorem run_exists (hh : R.IsThetaStableCartan h)
    (hl : ∀ X Y, T ⁅X, Y⁆ = ⁅T X, T Y⁆) (ht : B.FixesModuloPositive f T) :
    Nonempty (W.Run T) := by
  have hp := W.iterate_properties T hh hl ht
  have laws (i : Fin W.n) := cartanWallSwitch R h hh B _ (W.triple i) _ _ _ (W.crosses i)
    (W.iterate T i.val) (hp _ i.isLt.le).1 (hp _ i.isLt.le).2
  let r := fun i => large (W.s T i)
  let t := fun i => if r i then (W.s T i)⁻¹ else W.s T i
  refine ⟨⟨W.iterate T, r, t, W.s T, W.z T, by rw [iterate], ?_, fun _ => rfl, fun _ => rfl,
    ?_, ?_, fun i => large_iff _, fun i => (laws i).1, fun k hk => (hp k hk).2,
    fun k hk => (hp k hk).1, fun i => (laws i).2.2.1, ?_⟩⟩
  · intro i
    rw [W.iterate_step]
    change (W.triple i).switch (r i) (W.s T i) * _ = _
    simp only [RootTriple.switch, RootTriple.multiplier, t]
    split <;> rfl
  · intro i
    dsimp only [t]
    split_ifs with hr
    · rw [norm_inv]
      exact inv_le_one_of_one_le₀ ((large_iff _).mp hr).le
    · exact le_of_not_gt (mt (large_iff _).mpr hr)
  · intro i
    dsimp only [t]
    split_ifs with hr
    · exact mul_inv_cancel₀ (large_ne _ hr)
    · rfl
  · let Q := fun k => ‖B.positiveMinor (W.chamber k) (W.iterate T k)‖
    have he (i : Fin W.n) : Q (i.val+1) * ‖W.z T i‖ ^ 2 =
        (max 1 ‖W.s T i‖) ^ 2 * Q i.val := by
      have hm := ((laws i).2.2.2 (r i) (large_ne _)).2.2
      have heq : B.positiveMinor (W.chamber (i.val+1)) (W.iterate T (i.val+1)) * W.z T i ^ 2 =
          (if r i then W.s T i ^ 2 else 1) * B.positiveMinor (W.chamber i.val) (W.iterate T i.val) := by
        rw [W.iterate_step]
        exact hm
      have hn := congrArg (fun x : ℂ => ‖x‖) heq
      simp only [norm_mul, norm_pow] at hn
      dsimp only [Q]
      rw [hn]
      split_ifs with hr
      · rw [norm_pow, max_eq_right ((large_iff _).mp hr).le]
      · rw [norm_one, max_eq_left (le_of_not_gt (mt (large_iff _).mpr hr)), one_pow]
    have hprod := gallery_telescope Q (fun i => ‖W.z T i‖) (fun i => max 1 ‖W.s T i‖) he
    have h0 : Q 0 = ‖B.positiveMinor f T‖ := by dsimp only [Q]; rw [W.start, iterate]
    rw [h0] at hprod
    exact hprod

end RealReductiveGroup.CartanRootFrame.Gallery

/-- The determinant factors of the successive rank-one transformations telescope. -/
theorem cartanGalleryProduct {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) : CartanGalleryProductStatement R := by
  intro h hh B f W T hl ht
  exact W.run_exists T hh hl ht

end Langlands.RealReductive
