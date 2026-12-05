import Langlands.AbelianScheme.ComplexAppellHumbertTheta
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Algebra.Module.ZLattice.Basic

/-! # The Appell–Humbert Hermitian form of an ample line bundle is positive definite

This module proves `ComplexAppellHumbertAmplePositiveStatement`, the direction "ample ⇒ `H`
positive definite" of the Theorem of Lefschetz (Mumford, *Abelian Varieties*, §3). Write
`S(x, y) = E(i x, y)` for `E = F.realForm`. For a section `s` of `L^{⊗n}`, `n ≥ 1`, whose theta
function does not vanish at `0`, the function `|θ_s(z)| exp(-(π n / 2) S(z, z))` is periodic
and hence bounded. Liouville's theorem along complex lines then shows that `S` is positive
semidefinite and that `θ_s` is constant along the radical of `S`. Regular functions on the
affine generation locus of `s` are also constant along the radical, so the radical maps to
the origin under the exponential; being a complex subspace inside the discrete period lattice,
it is zero. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology Bornology
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme.ComplexAppellHumbert

open Langlands.AlgebraicGeometry.Picard

section Lattice

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [ProperSpace V] (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- A compact set meeting every coset of a full lattice. -/
theorem exists_isCompact_sub_mem :
    ∃ K : Set V, IsCompact K ∧ ∀ z : V, ∃ l ∈ Λ, z - l ∈ K := by
  have : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  have : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  let b := (Module.Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ Λ
  refine ⟨closure (ZSpan.fundamentalDomain b),
    (ZSpan.fundamentalDomain_isBounded b).isCompact_closure,
    fun z => ⟨ZSpan.floor b z, ?_, subset_closure ?_⟩⟩
  · exact (Module.Basis.ofZLatticeBasis_span ℝ Λ _).le (ZSpan.floor b z).2
  · rw [← ZSpan.fract_apply]
    exact ZSpan.fract_mem_fundamentalDomain b z

/-- A lattice-periodic function, continuous on a closed lattice-invariant set, is bounded
there. -/
theorem exists_bound_of_periodic {W : Type*} [NormedAddCommGroup W] {C : Set V}
    (hC : IsClosed C) (hCΛ : ∀ z ∈ C, ∀ l ∈ Λ, z - l ∈ C) {g : V → W} (hg : ContinuousOn g C)
    (hper : ∀ z, ∀ l ∈ Λ, g (z - l) = g z) : ∃ M, ∀ z ∈ C, ‖g z‖ ≤ M := by
  obtain ⟨K, hK, hcov⟩ := exists_isCompact_sub_mem Λ
  obtain ⟨M, hM⟩ := (hK.inter_right hC).exists_bound_of_continuousOn
    (hg.mono Set.inter_subset_right)
  refine ⟨M, fun z hz => ?_⟩
  obtain ⟨l, hl, hzl⟩ := hcov z
  rw [← hper z l hl]
  exact hM _ ⟨hzl, hCΛ z hz l hl⟩

end Lattice

section Forms

open Complex

variable {d : ℕ}

theorem smul_eq_re_add_im (t : ℂ) (x : Fin d → ℂ) : t • x = t.re • x + t.im • (I • x) := by
  ext i
  simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul]
  conv_lhs => rw [← Complex.re_add_im t]
  ring

theorem I_smul_I_smul (x : Fin d → ℂ) : I • I • x = -x := by
  rw [smul_smul, I_mul_I, neg_one_smul]

variable {E : LinearMap.BilinForm ℝ (Fin d → ℂ)} (halt : E.IsAlt)
  (hinv : ∀ x y, E (I • x) (I • y) = E x y)

include halt hinv in
/-- The real form `S(x, y) = E(i x, y)` is symmetric. -/
theorem symm_I (x y : Fin d → ℂ) : E (I • x) y = E (I • y) x := by
  rw [← hinv (I • x) y, I_smul_I_smul, LinearMap.map_neg, LinearMap.neg_apply, halt.neg_eq]

include halt in
/-- `S(t x, t x) = |t|² S(x, x)`. -/
theorem apply_smul_self (t : ℂ) (x : Fin d → ℂ) :
    E (I • (t • x)) (t • x) = Complex.normSq t * E (I • x) x := by
  rw [smul_eq_re_add_im t x]
  have h1 : E x (I • x) = -E (I • x) x := by rw [← halt.neg_eq]
  simp only [smul_add, smul_comm I (_ : ℝ) _, I_smul_I_smul, map_add, map_smul, map_neg,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul,
    halt.self_eq_zero, h1, Complex.normSq_apply]
  ring

include halt hinv in
/-- Expansion of `S(z + w, z + w)`. -/
theorem apply_add_self (z w : Fin d → ℂ) :
    E (I • (z + w)) (z + w) = E (I • z) z + 2 * E (I • z) w + E (I • w) w := by
  simp only [smul_add, map_add, LinearMap.add_apply]
  rw [symm_I halt hinv w z]
  ring

/-- The absolute value of the canonical factor: `|e_l(z)| = exp(π S(z, l) + (π/2) S(l, l))`. -/
theorem norm_appellHumbertFactor {Λ : Submodule ℤ (Fin d → ℂ)} (α : Λ → ℂ) (l : Λ)
    (hα : ‖α l‖ = 1) (z : Fin d → ℂ) :
    ‖appellHumbertFactor E α l z‖ =
      Real.exp (Real.pi * E (I • z) l + Real.pi / 2 * E (I • (l : Fin d → ℂ)) l) := by
  rw [appellHumbertFactor, norm_mul, hα, one_mul, Complex.norm_exp]
  congr 1
  simp [appellHumbertHermitian, Complex.add_re, Complex.mul_re]

theorem eq_zero_of_forall_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : ∀ r : ℝ, 0 ≤ 2 * r * a + r ^ 2 * b) :
    a = 0 := by
  have hb1 : 0 < b + 1 := by linarith
  have h1 := h (-a / (b + 1))
  have h2 : 2 * (-a / (b + 1)) * a + (-a / (b + 1)) ^ 2 * b = -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 := by
    field_simp
    ring
  rw [h2, le_div_iff₀ (by positivity), zero_mul, neg_nonneg] at h1
  have h3 : a ^ 2 ≤ 0 := by nlinarith [sq_nonneg a]
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm h3 (sq_nonneg a))

include halt hinv in
/-- If `S` is positive semidefinite, a vector with `S(x, x) = 0` lies in its radical. -/
theorem apply_eq_zero_of_nonneg (hpos : ∀ y, 0 ≤ E (I • y) y) {x : Fin d → ℂ}
    (hx : E (I • x) x = 0) (y : Fin d → ℂ) : E (I • x) y = 0 := by
  refine eq_zero_of_forall_nonneg (hpos y) fun r => ?_
  have h := hpos (x + r • y)
  rw [apply_add_self halt hinv, hx] at h
  simp only [smul_comm I r y, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  nlinarith [h]

include hinv in
/-- Complex multiples of a radical vector are radical. -/
theorem apply_smul_eq_zero {x : Fin d → ℂ} (hx : ∀ y, E (I • x) y = 0) (t : ℂ)
    (y : Fin d → ℂ) : E (I • (t • x)) y = 0 := by
  have hx' : E x y = 0 := by rw [← hinv]; exact hx _
  rw [smul_eq_re_add_im t x, smul_add, smul_comm I (_ : ℝ) _, smul_comm I (_ : ℝ) _,
    I_smul_I_smul]
  simp [hx, hx']

include halt hinv in
/-- `S` does not change along complex multiples of a radical vector. -/
theorem apply_add_smul_self {x : Fin d → ℂ} (hx : ∀ y, E (I • x) y = 0) (z : Fin d → ℂ)
    (t : ℂ) : E (I • (z + t • x)) (z + t • x) = E (I • z) z := by
  rw [apply_add_self halt hinv, symm_I halt hinv z (t • x), apply_smul_eq_zero hinv hx,
    apply_smul_eq_zero hinv hx]
  ring

/-- A real bilinear form on `ℂ^d` is continuous on the diagonal. -/
theorem continuous_apply_I_smul_self (E : LinearMap.BilinForm ℝ (Fin d → ℂ)) :
    Continuous fun z : Fin d → ℂ => E (I • z) z := by
  let E' : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap : ((Fin d → ℂ) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _).toLinearMap ∘ₗ E
  have hE' : Continuous E' := LinearMap.continuous_of_finiteDimensional E'
  exact (hE'.comp (continuous_const_smul I)).clm_apply continuous_id

end Forms

section Main

open Complex

variable {A : AbelianScheme ComplexBase} {u : ComplexExponential A} {L : LineBundle A.X.left}
  {F : ComplexIntegralAlternatingForm u.periodLattice} {α : u.periodLattice → ℂ}
  {c : ExponentialCoordinate u L} {n : ℕ}

/-- The function `ψ(z) = |θ(z)| exp(-(π n / 2) S(z, z))`. -/
def thetaNorm (c : ExponentialCoordinate u L) (F : ComplexIntegralAlternatingForm u.periodLattice)
    (s : L.powSections n) (z : Fin u.dimension → ℂ) : ℝ :=
  ‖theta c s z‖ * Real.exp (-(Real.pi * n / 2) * F.realForm (I • z) z)

theorem continuous_thetaNorm (s : L.powSections n) : Continuous (thetaNorm c F s) :=
  ((differentiable_theta c s).continuous.norm).mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_apply_I_smul_self F.realForm)))

/-- `ψ` is periodic under the periods. -/
theorem thetaNorm_add (hc : c.IsAppellHumbert F α) (s : L.powSections n)
    (z : Fin u.dimension → ℂ) (l : u.periodLattice) :
    thetaNorm c F s (z + l) = thetaNorm c F s z := by
  unfold thetaNorm
  rw [theta_add_period c hc s z l, norm_mul, norm_pow,
    norm_appellHumbertFactor α l (hc.1 l) z,
    apply_add_self F.alternating F.complex_invariant z l, ← Real.exp_nat_mul]
  calc Real.exp (n * (Real.pi * F.realForm (I • z) l +
          Real.pi / 2 * F.realForm (I • (l : Fin u.dimension → ℂ)) l)) * ‖theta c s z‖ *
        Real.exp (-(Real.pi * n / 2) * (F.realForm (I • z) z + 2 * F.realForm (I • z) l +
          F.realForm (I • (l : Fin u.dimension → ℂ)) l))
      = ‖theta c s z‖ * (Real.exp (n * (Real.pi * F.realForm (I • z) l +
          Real.pi / 2 * F.realForm (I • (l : Fin u.dimension → ℂ)) l)) *
        Real.exp (-(Real.pi * n / 2) * (F.realForm (I • z) z + 2 * F.realForm (I • z) l +
          F.realForm (I • (l : Fin u.dimension → ℂ)) l))) := by ring
    _ = ‖theta c s z‖ * Real.exp (-(Real.pi * n / 2) * F.realForm (I • z) z) := by
      rw [← Real.exp_add]
      congr 2
      ring

theorem thetaNorm_sub (hc : c.IsAppellHumbert F α) (s : L.powSections n)
    (z : Fin u.dimension → ℂ) (l : Fin u.dimension → ℂ) (hl : l ∈ u.periodLattice) :
    thetaNorm c F s (z - l) = thetaNorm c F s z := by
  have h := thetaNorm_add hc s (z - l) ⟨l, hl⟩
  rw [sub_add_cancel] at h
  exact h.symm

/-- `ψ` is bounded. -/
theorem exists_thetaNorm_le (hc : c.IsAppellHumbert F α) (s : L.powSections n) :
    ∃ M, ∀ z, thetaNorm c F s z ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_of_periodic u.periodLattice isClosed_univ
    (fun _ _ _ _ => Set.mem_univ _) (continuous_thetaNorm (c := c) (F := F) s).continuousOn
    (fun z l hl => thetaNorm_sub hc s z l hl)
  exact ⟨M, fun z => (Real.le_norm_self _).trans (hM z (Set.mem_univ _))⟩

theorem norm_theta_eq (s : L.powSections n) (z : Fin u.dimension → ℂ) :
    ‖theta c s z‖ = thetaNorm c F s z * Real.exp ((Real.pi * n / 2) * F.realForm (I • z) z) := by
  unfold thetaNorm
  rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]

/-- **Step 1.** If the theta function of a section of a positive power does not vanish at the
origin, then `S` is positive semidefinite. -/
theorem nonneg_of_theta_ne_zero (hc : c.IsAppellHumbert F α) (hn : 1 ≤ n)
    {s : L.powSections n} (h0 : theta c s 0 ≠ 0) (y : Fin u.dimension → ℂ) :
    0 ≤ F.realForm (I • y) y := by
  by_contra hneg
  push Not at hneg
  obtain ⟨M, hM⟩ := exists_thetaNorm_le hc s
  have hκ : 0 < Real.pi * n / 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hbound : ∀ t : ℂ, ‖theta c s (t • y)‖ ≤
      M * Real.exp ((Real.pi * n / 2) * (Complex.normSq t * F.realForm (I • y) y)) := by
    intro t
    rw [norm_theta_eq (F := F),
      apply_smul_self F.alternating t y]
    exact mul_le_mul_of_nonneg_right (hM _) (Real.exp_pos _).le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans ((hbound 0).trans (by simp))
  have hdiff : Differentiable ℂ fun t : ℂ => theta c s (t • y) :=
    (differentiable_theta c s).comp (differentiable_id.smul_const y)
  have hbdd : IsBounded (Set.range fun t : ℂ => theta c s (t • y)) := by
    refine isBounded_iff_forall_norm_le.2 ⟨M, ?_⟩
    rintro _ ⟨t, rfl⟩
    refine (hbound t).trans ?_
    calc M * Real.exp ((Real.pi * n / 2) * (Complex.normSq t * F.realForm (I • y) y))
        ≤ M * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hM0
          rw [Real.exp_le_one_iff]
          exact mul_nonpos_of_nonneg_of_nonpos hκ.le
            (mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg t) hneg.le)
      _ = M := mul_one M
  have hconst : ∀ t : ℂ, theta c s (t • y) = theta c s 0 := fun t => by
    rw [hdiff.apply_eq_apply_of_bounded hbdd t 0, zero_smul]
  have hlim : Tendsto (fun r : ℝ =>
      M * Real.exp ((Real.pi * n / 2) * (r ^ 2 * F.realForm (I • y) y))) atTop (𝓝 (M * 0)) := by
    refine (Real.tendsto_exp_atBot.comp ?_).const_mul M
    have h1 : Tendsto (fun r : ℝ => r ^ 2 * F.realForm (I • y) y) atTop atBot :=
      (tendsto_pow_atTop two_ne_zero).atTop_mul_const_of_neg hneg
    exact h1.const_mul_atBot hκ
  have hle : ∀ r : ℝ, ‖theta c s 0‖ ≤
      M * Real.exp ((Real.pi * n / 2) * (r ^ 2 * F.realForm (I • y) y)) := by
    intro r
    have h := hbound (r : ℂ)
    rw [hconst, Complex.normSq_ofReal, ← sq] at h
    exact h
  rw [mul_zero] at hlim
  have h00 : ‖theta c s 0‖ ≤ 0 := ge_of_tendsto' hlim hle
  exact h0 (norm_le_zero_iff.mp h00)

/-- **Step 2.** Theta functions are constant along complex multiples of a radical vector of
`S`. -/
theorem theta_add_smul (hc : c.IsAppellHumbert F α) (s : L.powSections n)
    {x : Fin u.dimension → ℂ} (hx : ∀ y, F.realForm (I • x) y = 0) (z : Fin u.dimension → ℂ)
    (t : ℂ) : theta c s (z + t • x) = theta c s z := by
  obtain ⟨M, hM⟩ := exists_thetaNorm_le hc s
  have hdiff : Differentiable ℂ fun t : ℂ => theta c s (z + t • x) :=
    (differentiable_theta c s).comp ((differentiable_id.smul_const x).const_add z)
  have hbdd : IsBounded (Set.range fun t : ℂ => theta c s (z + t • x)) := by
    refine isBounded_iff_forall_norm_le.2
      ⟨M * Real.exp ((Real.pi * n / 2) * F.realForm (I • z) z), ?_⟩
    rintro _ ⟨t, rfl⟩
    rw [norm_theta_eq (F := F), apply_add_smul_self F.alternating F.complex_invariant hx]
    exact mul_le_mul_of_nonneg_right (hM _) (Real.exp_pos _).le
  have h := hdiff.apply_eq_apply_of_bounded hbdd t 0
  simpa using h

/-- **Step 3.** Along complex multiples of a radical vector through the origin, every regular
function on the generation locus `X_s` of `s` is constant. -/
theorem complexLocalValue_smul_eq (hc : c.IsAppellHumbert F α) {s : L.powSections n}
    (h0 : theta c s 0 ≠ 0) {x : Fin u.dimension → ℂ} (hx : ∀ y, F.realForm (I • x) y = 0)
    (g : Γ(A.X.left, L.sectionOpen s)) (t : ℂ) :
    complexLocalValue A (u.exp (t • x)) (L.sectionOpen s) g =
      complexLocalValue A (u.exp 0) (L.sectionOpen s) g := by
  set ψ := thetaNorm c F s
  set K := {z : Fin u.dimension → ℂ | ψ z = ψ 0}
  have hψ0 : ψ 0 ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr h0) (Real.exp_pos _).ne'
  have hK : IsClosed K := isClosed_eq (continuous_thetaNorm s) continuous_const
  have hKΛ : ∀ z ∈ K, ∀ l ∈ u.periodLattice, z - l ∈ K := fun z hz l hl => by
    simp only [K, Set.mem_ofPred_eq] at hz ⊢
    rw [← hz]
    exact thetaNorm_sub hc s z l hl
  have hKO : ∀ z ∈ K, u.expPoint z ∈ L.sectionOpen s := fun z hz => by
    rw [← theta_ne_zero_iff c s z]
    intro hθ
    apply hψ0
    simp only [K, Set.mem_ofPred_eq] at hz
    rw [← hz]
    simp [ψ, thetaNorm, hθ]
  have hline : ∀ t : ℂ, t • x ∈ K := fun t => by
    simp only [K, Set.mem_ofPred_eq, ψ, thetaNorm]
    have h1 := theta_add_smul hc s hx 0 t
    have h2 := apply_add_smul_self F.alternating F.complex_invariant hx 0 t
    rw [zero_add] at h1 h2
    rw [h1, h2]
  set φ := fun z : Fin u.dimension → ℂ => complexLocalValue A (u.exp z) (L.sectionOpen s) g
  have hφ : ContinuousOn φ K := fun z hz =>
    (u.analyticAt z _ g (hKO z hz)).continuousAt.continuousWithinAt
  have hφper : ∀ z, ∀ l ∈ u.periodLattice, φ (z - l) = φ z := fun z l hl => by
    have h := exp_add_period u (z - l) ⟨l, hl⟩
    simp only [sub_add_cancel] at h
    simp only [φ, ← h]
  obtain ⟨M, hM⟩ := exists_bound_of_periodic u.periodLattice hK hKΛ hφ hφper
  have hdiff : Differentiable ℂ fun t : ℂ => φ (t • x) := fun t =>
    (u.analyticAt (t • x) _ g (hKO _ (hline t))).differentiableAt.comp t
      ((differentiable_id.smul_const x) t)
  have hbdd : IsBounded (Set.range fun t : ℂ => φ (t • x)) := by
    refine isBounded_iff_forall_norm_le.2 ⟨M, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hM _ (hline t)
  have h := hdiff.apply_eq_apply_of_bounded hbdd t 0
  simpa [φ] using h

end Main

/-- **Theorem of Lefschetz, ample ⇒ positive.** The Appell–Humbert Hermitian form of an ample
line bundle on a complex abelian scheme is positive definite. -/
theorem complexAppellHumbertAmplePositive : ComplexAppellHumbertAmplePositiveStatement := by
  intro A u L hL F α c hc x hx
  obtain ⟨n, hn, s, hs0, haff⟩ := hL.2 (u.expPoint 0)
  have h0 : theta c s 0 ≠ 0 := (theta_ne_zero_iff c s 0).2 hs0
  have hpos := nonneg_of_theta_ne_zero hc hn h0
  refine (hpos x).lt_of_ne fun hxx => hx ?_
  have hrad := apply_eq_zero_of_nonneg F.alternating F.complex_invariant hpos hxx.symm
  have hmem : ∀ t : ℂ, t • x ∈ u.periodLattice := by
    intro t
    have hU : u.expPoint (t • x) ∈ L.sectionOpen s := by
      rw [← theta_ne_zero_iff c s]
      have h := theta_add_smul hc s hrad 0 t
      rw [zero_add] at h
      rw [h]
      exact h0
    have hpq := eq_of_forall_complexLocalValue_eq haff hU hs0
      (fun g => complexLocalValue_smul_eq hc h0 hrad g t)
    show u.exp (t • x) = 0
    rw [hpq, map_zero]
  let f : ℂ → u.periodLattice := fun t => ⟨t • x, hmem t⟩
  have hf : Continuous f := (continuous_id.smul continuous_const).subtype_mk _
  have h10 := congrArg Subtype.val (PreconnectedSpace.constant inferInstance hf (x := 1) (y := 0))
  simpa [f] using h10

end Langlands.AbelianScheme.ComplexAppellHumbert
