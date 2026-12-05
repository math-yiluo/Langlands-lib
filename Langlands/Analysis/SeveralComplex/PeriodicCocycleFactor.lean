import Langlands.Analysis.SeveralComplex.PeriodicCocycle
import Langlands.Analysis.SeveralComplex.PeriodicDDbar

/-! # Canonical factors of automorphy for periodic holomorphic cocycles

Let `D : PeriodicCocycle b ι` be a holomorphic cocycle on a `Λ`-periodic open cover of a
finite-dimensional complex normed space `V`, with `Λ`-periodic transition functions, where `Λ`
is the lattice spanned by the real basis `b`. The main theorem
`PeriodicCocycle.exists_appellHumbert` produces nonvanishing holomorphic functions `c i` on
`W i` with `c j = G i j * c i` (a holomorphic trivialization of the pulled back line bundle on
`V`) that transform under the lattice by a canonical factor of automorphy:
`c i (z + l) = α(l) exp (π H(z, l) + (π / 2) H(l, l)) c i z` with `|α(l)| = 1`, where
`H(x, y) = E(i x, y) + i E(x, y)` (`hermitianOfImag`) for a real alternating form `E` that is
invariant under `i` and takes integer values on `Λ × Λ`. This is the analytic content of the
Appell–Humbert theorem (Mumford, *Abelian varieties*, §2) for the line bundle on the complex
torus `V / Λ` defined by the cocycle; the proof is the classical one through hermitian metrics
and the `∂∂̄`-lemma on the torus.

Proof outline:

1. `PeriodicCocycle.exists_metric` gives a periodic hermitian metric `φ`; the Levi forms of the
   functions `log φ i` agree on overlaps (the Levi form of `log ‖G i j‖²` vanishes) and glue to
   a smooth periodic family of forms `Θ` (the curvature form).
2. The periodic `∂∂̄`-lemma `exists_periodic_leviForm_add_const_of_locally` writes
   `Θ = leviForm ψ + T` with `ψ` smooth periodic and `T` a constant symmetric `i`-invariant
   form (`exists_metric_potential`).
3. With `Q(z) = T(z, z) / 4`, whose Levi form is `T`, the functions
   `p i = log φ i - ψ - Q` are pluriharmonic and satisfy `p j = p i + log ‖G i j‖²`; the unitary
   trivialization `PeriodicCocycle.exists_unitary_trivialization` gives `c i` with
   `‖c i‖² = exp (p i)`.
4. Since `log φ i` and `ψ` are periodic, `‖c i (z + l)‖ = ‖exp X_l(z)‖ ‖c i z‖` with
   `X_l(z) = π H(z, l) + (π / 2) H(l, l)` and `E(x, y) = T(i x, y) / (4π)`; the function
   `c i (z + l) / c i z * exp (-X_l(z))` is independent of `i`, entire and of norm one, hence
   a constant `α(l)` (`exists_factor`).
5. Comparing the two ways of translating by `l₁ + l₂` gives `exp (2π i E(l₁, l₂)) = 1`, so
   `E(l₁, l₂)` is an integer. -/

noncomputable section
set_option autoImplicit false

open Set Filter Topology Complex
open Langlands.Analysis.PeriodicFourier
open scoped ContDiff

namespace Langlands.Analysis.SeveralComplex

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {J : Type*} [Fintype J]

section Hermitian

omit [FiniteDimensional ℂ V]

/-- The form `H(x, y) = E(i x, y) + i E(x, y)` attached to a real bilinear form `E`. When `E`
is alternating and invariant under `i`, it is the hermitian form with imaginary part `E`,
complex linear in `x`. -/
def hermitianOfImag (E : V →L[ℝ] V →L[ℝ] ℝ) (x y : V) : ℂ :=
  (E (I • x) y : ℂ) + I * (E x y : ℂ)

theorem hermitianOfImag_zero_left (E : V →L[ℝ] V →L[ℝ] ℝ) (y : V) :
    hermitianOfImag E 0 y = 0 := by
  simp [hermitianOfImag]

theorem hermitianOfImag_add_left (E : V →L[ℝ] V →L[ℝ] ℝ) (x x' y : V) :
    hermitianOfImag E (x + x') y = hermitianOfImag E x y + hermitianOfImag E x' y := by
  simp only [hermitianOfImag, smul_add, map_add, add_apply, ofReal_add]
  ring

theorem re_hermitianOfImag (E : V →L[ℝ] V →L[ℝ] ℝ) (x y : V) :
    (hermitianOfImag E x y).re = E (I • x) y := by
  simp [hermitianOfImag]

/-- `x ↦ H(x, y)` is the complex linear extension of the real linear form `x ↦ E(i x, y)`. -/
theorem hermitianOfImag_eq_extend (E : V →L[ℝ] V →L[ℝ] ℝ) (y x : V) :
    hermitianOfImag E x y =
      (StrongDual.extendRCLikeL (𝕜 := ℂ) (F := V) : StrongDual ℝ V →L[ℝ] StrongDual ℂ V)
        ((E.flip y).comp mulI) x := by
  have hΦ : ∀ (f : StrongDual ℝ V) (v : V),
      (StrongDual.extendRCLikeL (𝕜 := ℂ) (F := V) : StrongDual ℝ V →L[ℝ] StrongDual ℂ V) f v =
        (f v : ℂ) - I * (f (I • v) : ℂ) := fun f v => rfl
  rw [hΦ]
  simp only [ContinuousLinearMap.comp_apply, mulI_apply, ContinuousLinearMap.flip_apply,
    I_smul_I_smul, map_neg, ofReal_neg, hermitianOfImag]
  ring

theorem differentiable_hermitianOfImag (E : V →L[ℝ] V →L[ℝ] ℝ) (y : V) :
    Differentiable ℂ fun x => hermitianOfImag E x y := by
  have e : (fun x => hermitianOfImag E x y) = fun x =>
      (StrongDual.extendRCLikeL (𝕜 := ℂ) (F := V) : StrongDual ℝ V →L[ℝ] StrongDual ℂ V)
        ((E.flip y).comp mulI) x := funext fun x => hermitianOfImag_eq_extend E y x
  rw [e]
  exact ContinuousLinearMap.differentiable _

/-- For an alternating `i`-invariant form `E`, `H(x, y) - H(y, x) = 2 i E(x, y)`. -/
theorem hermitianOfImag_sub_swap (E : V →L[ℝ] V →L[ℝ] ℝ) (hanti : ∀ x y, E y x = -E x y)
    (hI : ∀ x y, E (I • x) (I • y) = E x y) (x y : V) :
    hermitianOfImag E x y - hermitianOfImag E y x = 2 * I * E x y := by
  have h1 : E (I • y) x = E (I • x) y := by
    rw [hanti, ← hI x (I • y), I_smul_I_smul, map_neg, neg_neg]
  simp only [hermitianOfImag, h1, hanti x y, ofReal_neg]
  ring

end Hermitian

section Smooth

/-- A family of bilinear forms is smooth at a point if all its values are. -/
theorem contDiffAt_of_apply_apply {Φ : V → V →L[ℝ] V →L[ℝ] ℝ} {z : V}
    (h : ∀ a a', ContDiffAt ℝ ∞ (fun w => Φ w a a') z) : ContDiffAt ℝ ∞ Φ z := by
  rw [← contDiffWithinAt_univ]
  exact contDiffWithinAt_clm_apply.2 fun a => contDiffWithinAt_clm_apply.2 fun a' =>
    (h a a').contDiffWithinAt

theorem contDiffAt_leviForm {u : V → ℝ} {U : Set V} (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    {z : V} (hz : z ∈ U) : ContDiffAt ℝ ∞ (leviForm u) z := by
  have h2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ u)) U :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1
      ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hu).2).2
  have hD := h2.contDiffAt (hU.mem_nhds hz)
  refine contDiffAt_of_apply_apply fun a a' => ?_
  simp only [leviForm_apply]
  exact ((hD.clm_apply contDiffAt_const).clm_apply contDiffAt_const).add
    ((hD.clm_apply contDiffAt_const).clm_apply contDiffAt_const)

end Smooth

omit [FiniteDimensional ℂ V] in
theorem latticePoint_add (b : Module.Basis J ℝ V) (m m' : J → ℤ) :
    latticePoint b (m + m') = latticePoint b m + latticePoint b m' := by
  simp only [latticePoint, Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]

namespace PeriodicCocycle

variable {b : Module.Basis J ℝ V} {ι : Type*} (D : PeriodicCocycle b ι)

/-- **Curvature of a periodic metric.** There are a metric `φ` as in `exists_metric`, a smooth
periodic function `ψ` and a constant symmetric `i`-invariant form `T` such that the Levi form
of `log φ i` is `leviForm ψ + T` on `W i`. -/
theorem exists_metric_potential :
    ∃ (φ : ι → V → ℝ) (ψ : V → ℝ) (T : V →L[ℝ] V →L[ℝ] ℝ),
      (∀ i, ContDiffOn ℝ ∞ (φ i) (D.W i)) ∧ (∀ i, ∀ z ∈ D.W i, 0 < φ i z) ∧
      (∀ i, IsPeriodic b (φ i)) ∧
      (∀ i j, ∀ z ∈ D.W i, z ∈ D.W j → φ j z = ‖D.G i j z‖ ^ 2 * φ i z) ∧
      ContDiff ℝ ∞ ψ ∧ IsPeriodic b ψ ∧
      (∀ x y, T x y = T y x) ∧ (∀ x y, T (I • x) (I • y) = T x y) ∧
      ∀ i, ∀ z ∈ D.W i, leviForm (fun w => Real.log (φ i w)) z = leviForm ψ z + T := by
  classical
  obtain ⟨φ, hφs, hφp, hφper, hφt⟩ := D.exists_metric
  choose idx hidx using D.exists_mem_W
  have hlogs : ∀ i, ∀ z ∈ D.W i, ContDiffAt ℝ ∞ (fun w => Real.log (φ i w)) z := fun i z hz =>
    ((hφs i).contDiffAt ((D.isOpen_W i).mem_nhds hz)).log (hφp i z hz).ne'
  have hlogsOn : ∀ i, ContDiffOn ℝ ∞ (fun w => Real.log (φ i w)) (D.W i) := fun i z hz =>
    (hlogs i z hz).contDiffWithinAt
  -- the Levi forms of the local potentials `log φ i` agree on overlaps
  have hkey : ∀ i j, ∀ z ∈ D.W i, z ∈ D.W j →
      leviForm (fun w => Real.log (φ j w)) z = leviForm (fun w => Real.log (φ i w)) z := by
    intro i j z hi hj
    have hU : D.W i ∩ D.W j ∈ 𝓝 z :=
      inter_mem ((D.isOpen_W i).mem_nhds hi) ((D.isOpen_W j).mem_nhds hj)
    have hG0 := D.G_ne_zero i j z hi hj
    have e : (fun w => Real.log (φ j w)) =ᶠ[𝓝 z]
        fun w => Real.log (‖D.G i j w‖ ^ 2) + Real.log (φ i w) := by
      filter_upwards [hU] with w hw
      rw [hφt i j w hw.1 hw.2, Real.log_mul
        (pow_pos (norm_pos_iff.2 (D.G_ne_zero i j w hw.1 hw.2)) 2).ne' (hφp i w hw.1).ne']
    have h1 : ContDiffAt ℝ 2 (fun w => Real.log (‖D.G i j w‖ ^ 2)) z :=
      contDiffAt_infty.1 ((D.contDiffAt_norm_sq_G hi hj).log
        (pow_pos (norm_pos_iff.2 hG0) 2).ne') 2
    have h2 : ContDiffAt ℝ 2 (fun w => Real.log (φ i w)) z := contDiffAt_infty.1 (hlogs i z hi) 2
    rw [leviForm_congr e, leviForm_add h1 h2,
      leviForm_log_norm_sq_eq_zero ((D.isOpen_W i).inter (D.isOpen_W j))
        (D.differentiableOn_G i j) ⟨hi, hj⟩ hG0, zero_add]
  -- the curvature form
  set Θ : V → V →L[ℝ] V →L[ℝ] ℝ := fun z => leviForm (fun w => Real.log (φ (idx z) w)) z
    with hΘdef
  have hΘ : ∀ i, ∀ z ∈ D.W i, Θ z = leviForm (fun w => Real.log (φ i w)) z := fun i z hz =>
    hkey i (idx z) z hz (hidx z)
  have hΘe : ∀ z, Θ =ᶠ[𝓝 z] leviForm (fun w => Real.log (φ (idx z) w)) := fun z => by
    filter_upwards [(D.isOpen_W (idx z)).mem_nhds (hidx z)] with w hw
    exact hΘ (idx z) w hw
  have hΘs : ContDiff ℝ ∞ Θ := contDiff_iff_contDiffAt.2 fun z =>
    (contDiffAt_leviForm (D.isOpen_W (idx z)) (hlogsOn (idx z)) (hidx z)).congr_of_eventuallyEq
      (hΘe z)
  have hΘper : IsPeriodic b Θ := by
    intro m z
    have hi : z + latticePoint b m ∈ D.W (idx (z + latticePoint b m)) := hidx _
    have hz : z ∈ D.W (idx (z + latticePoint b m)) := (D.mem_W_add _ m z).1 hi
    rw [hΘ _ _ hi, hΘ _ z hz]
    refine isPeriodic_leviForm (fun m' w => ?_) m z
    simp only [hφper _ m' w]
  have hloc : ∀ z, ∃ u : V → ℝ, ContDiffAt ℝ 3 u z ∧ Θ =ᶠ[𝓝 z] leviForm u := fun z =>
    ⟨_, contDiffAt_infty.1 (hlogs (idx z) z (hidx z)) 3, hΘe z⟩
  obtain ⟨ψ, hψs, hψp, hψ⟩ := exists_periodic_leviForm_add_const_of_locally b hΘs hΘper hloc
  have h0 : (0 : V) ∈ D.W (idx 0) := hidx 0
  have hl2 : ContDiffAt ℝ 2 (fun w => Real.log (φ (idx 0) w)) 0 :=
    contDiffAt_infty.1 (hlogs _ 0 h0) 2
  have hψ2 : ContDiffAt ℝ 2 ψ 0 := contDiffAt_infty.1 hψs.contDiffAt 2
  refine ⟨φ, ψ, Θ 0 - leviForm ψ 0, hφs, hφp, hφper, hφt, hψs, hψp, fun x y => ?_,
    fun x y => ?_, fun i z hz => ?_⟩
  · simp only [sub_apply, hΘ _ 0 h0]
    rw [leviForm_symm hl2 x y, leviForm_symm hψ2 x y]
  · simp only [sub_apply, hΘ _ 0 h0, leviForm_I_smul]
  · rw [← hΘ i z hz]
    exact hψ z

omit [FiniteDimensional ℂ V] in
/-- **The factor of automorphy is canonical up to a unimodular constant.** If holomorphic
nonvanishing `c i` with `c j = G i j * c i` satisfy `‖c i (z + l)‖ = ‖exp (X z)‖ ‖c i z‖` for a
lattice vector `l` and an entire function `X`, then
`c i (z + l) = a * exp (X z) * c i z` for a constant `a` of norm one. -/
theorem exists_factor (c : ι → V → ℂ) (hcd : ∀ i, DifferentiableOn ℂ (c i) (D.W i))
    (hc0 : ∀ i, ∀ z ∈ D.W i, c i z ≠ 0)
    (hcG : ∀ i j, ∀ z ∈ D.W i, z ∈ D.W j → c j z = D.G i j z * c i z)
    (m : J → ℤ) {X : V → ℂ} (hX : Differentiable ℂ X)
    (hn : ∀ i, ∀ z ∈ D.W i,
      ‖c i (z + latticePoint b m)‖ = ‖Complex.exp (X z)‖ * ‖c i z‖) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ i, ∀ z ∈ D.W i,
      c i (z + latticePoint b m) = a * Complex.exp (X z) * c i z := by
  classical
  choose idx hidx using D.exists_mem_W
  have hWl : ∀ i, ∀ z ∈ D.W i, z + latticePoint b m ∈ D.W i := fun i z hz =>
    (D.mem_W_add i m z).2 hz
  set f : ι → V → ℂ := fun i z =>
    c i (z + latticePoint b m) * (c i z)⁻¹ * Complex.exp (-X z) with hf
  have hfeq : ∀ i j, ∀ z ∈ D.W i, z ∈ D.W j → f j z = f i z := by
    intro i j z hi hj
    simp only [hf]
    rw [hcG i j z hi hj, hcG i j (z + latticePoint b m) (hWl i z hi) (hWl j z hj),
      D.isPeriodic_G i j m z]
    have h1 := D.G_ne_zero i j z hi hj
    have h2 := hc0 i z hi
    field_simp
  set F : V → ℂ := fun z => f (idx z) z with hF
  have hFf : ∀ i, ∀ z ∈ D.W i, F z = f i z := fun i z hz => hfeq i (idx z) z hz (hidx z)
  have hfd : ∀ i, ∀ z ∈ D.W i, DifferentiableAt ℂ (f i) z := by
    intro i z hz
    have h1 : DifferentiableAt ℂ (fun w => c i (w + latticePoint b m)) z :=
      ((hcd i).differentiableAt ((D.isOpen_W i).mem_nhds (hWl i z hz))).comp z
        (differentiableAt_id.add_const _)
    have h2 : DifferentiableAt ℂ (c i) z := (hcd i).differentiableAt ((D.isOpen_W i).mem_nhds hz)
    exact (h1.mul (h2.fun_inv (hc0 i z hz))).mul (hX z).neg.cexp
  have hFd : Differentiable ℂ F := fun z => by
    refine (hfd (idx z) z (hidx z)).congr_of_eventuallyEq ?_
    filter_upwards [(D.isOpen_W (idx z)).mem_nhds (hidx z)] with w hw
    exact hFf (idx z) w hw
  have hFn : ∀ z, ‖F z‖ = 1 := by
    intro z
    rw [hFf (idx z) z (hidx z)]
    simp only [hf]
    rw [norm_mul, norm_mul, norm_inv, hn (idx z) z (hidx z)]
    have h1 : ‖Complex.exp (X z)‖ * ‖Complex.exp (-X z)‖ = 1 := by
      rw [← norm_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, norm_one]
    have h2 : ‖c (idx z) z‖ ≠ 0 := norm_ne_zero_iff.2 (hc0 _ z (hidx z))
    rw [mul_assoc ‖Complex.exp (X z)‖, mul_inv_cancel₀ h2, mul_one, h1]
  have hconst : ∀ z, F z = F 0 := fun z =>
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm isPreconnected_univ isOpen_univ
      hFd.differentiableOn (mem_univ 0)
      (isMaxOn_iff.2 fun w _ => by simp only [Function.comp_apply, hFn, le_refl]) (mem_univ z)
  refine ⟨F 0, hFn 0, fun i z hz => ?_⟩
  have h := (hFf i z hz).symm.trans (hconst z)
  simp only [hf] at h
  rw [← h]
  have hc := hc0 i z hz
  rw [show c i (z + latticePoint b m) * (c i z)⁻¹ * Complex.exp (-X z) * Complex.exp (X z) *
      c i z = c i (z + latticePoint b m) * ((c i z)⁻¹ * c i z) *
        (Complex.exp (-X z) * Complex.exp (X z)) by ring,
    inv_mul_cancel₀ hc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one, mul_one]

/-- **Appell–Humbert data of a periodic holomorphic cocycle.** There are nonvanishing
holomorphic functions `c i` on `W i` with `c j = G i j * c i` and a real bilinear form `E`,
alternating, invariant under multiplication by `i` and integral on the lattice, such that the
`c i` transform under each lattice vector `l` by the factor
`α(l) exp (π H(z, l) + (π / 2) H(l, l))` with `|α(l)| = 1` and `H = hermitianOfImag E`. -/
theorem exists_appellHumbert :
    ∃ (c : ι → V → ℂ) (E : V →L[ℝ] V →L[ℝ] ℝ),
      (∀ i, DifferentiableOn ℂ (c i) (D.W i)) ∧ (∀ i, ∀ z ∈ D.W i, c i z ≠ 0) ∧
      (∀ i j, ∀ z ∈ D.W i, z ∈ D.W j → c j z = D.G i j z * c i z) ∧
      (∀ x, E x x = 0) ∧ (∀ x y, E (I • x) (I • y) = E x y) ∧
      (∀ m m' : J → ℤ, ∃ n : ℤ, E (latticePoint b m) (latticePoint b m') = n) ∧
      ∀ m : J → ℤ, ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ i, ∀ z ∈ D.W i,
        c i (z + latticePoint b m) =
          a * Complex.exp ((Real.pi : ℂ) * hermitianOfImag E z (latticePoint b m) +
            (Real.pi : ℂ) / 2 * hermitianOfImag E (latticePoint b m) (latticePoint b m)) *
            c i z := by
  classical
  obtain ⟨φ, ψ, T, hφs, hφp, hφper, hφt, hψs, hψp, hTs, hTI, hlev⟩ := D.exists_metric_potential
  -- the quadratic function with Levi form `T`
  set Q : V → ℝ := fun w => ((4 : ℝ)⁻¹ • T) w w with hQ
  have hQs : ContDiff ℝ ∞ Q := ((4 : ℝ)⁻¹ • T).contDiff.clm_apply contDiff_id
  have hQL : ∀ z, leviForm Q z = T := by
    intro z
    ext x y
    rw [hQ, leviForm_bilin_self]
    simp only [smul_apply, smul_eq_mul]
    rw [hTI x y, hTI y x, hTs y x]
    ring
  -- the pluriharmonic functions
  set p : ι → V → ℝ := fun i w => Real.log (φ i w) - ψ w - Q w with hp
  have hlogs : ∀ i, ∀ z ∈ D.W i, ContDiffAt ℝ ∞ (fun w => Real.log (φ i w)) z := fun i z hz =>
    ((hφs i).contDiffAt ((D.isOpen_W i).mem_nhds hz)).log (hφp i z hz).ne'
  have hps : ∀ i, ContDiffOn ℝ 2 (p i) (D.W i) := fun i z hz =>
    (contDiffAt_infty.1 (((hlogs i z hz).sub hψs.contDiffAt).sub hQs.contDiffAt) 2).contDiffWithinAt
  have hpL : ∀ i, ∀ z ∈ D.W i, leviForm (p i) z = 0 := by
    intro i z hz
    have h1 := contDiffAt_infty.1 (hlogs i z hz) 2
    have h2 : ContDiffAt ℝ 2 ψ z := contDiffAt_infty.1 hψs.contDiffAt 2
    have h3 : ContDiffAt ℝ 2 Q z := contDiffAt_infty.1 hQs.contDiffAt 2
    rw [hp]
    dsimp only
    rw [leviForm_sub (h1.sub h2) h3, leviForm_sub h1 h2, hlev i z hz, hQL z]
    abel
  have hpG : ∀ i j, ∀ z ∈ D.W i, z ∈ D.W j → p j z = p i z + Real.log (‖D.G i j z‖ ^ 2) := by
    intro i j z hi hj
    simp only [hp]
    rw [hφt i j z hi hj, Real.log_mul
      (pow_pos (norm_pos_iff.2 (D.G_ne_zero i j z hi hj)) 2).ne' (hφp i z hi).ne']
    ring
  obtain ⟨c, hcd, hc0, hcG, hcn⟩ := D.exists_unitary_trivialization p hps hpL hpG
  -- the alternating form
  set E : V →L[ℝ] V →L[ℝ] ℝ := (4 * Real.pi)⁻¹ • T.comp mulI with hE
  have hEapp : ∀ x y, E x y = (4 * Real.pi)⁻¹ * T (I • x) y := fun x y => by
    simp only [hE, smul_apply, ContinuousLinearMap.comp_apply, mulI_apply,
      smul_eq_mul]
  have hEre : ∀ x y, E (I • x) y = -((4 * Real.pi)⁻¹ * T x y) := fun x y => by
    rw [hEapp, I_smul_I_smul, map_neg, neg_apply]
    ring
  have hEalt : ∀ x, E x x = 0 := by
    intro x
    have h1 := hTI (I • x) x
    rw [I_smul_I_smul, map_neg, neg_apply, hTs x (I • x)] at h1
    have h2 : T (I • x) x = 0 := by linarith
    rw [hEapp, h2, mul_zero]
  have hEI : ∀ x y, E (I • x) (I • y) = E x y := fun x y => by
    rw [hEapp, hEapp, hTI]
  have hEanti : ∀ x y, E y x = -E x y := by
    intro x y
    have h := hEalt (x + y)
    simp only [map_add, add_apply, hEalt] at h
    linarith
  -- the factor of automorphy
  set X : V → V → ℂ := fun z l => (Real.pi : ℂ) * hermitianOfImag E z l +
    (Real.pi : ℂ) / 2 * hermitianOfImag E l l with hX
  have hXre : ∀ z l, (X z l).re = -(T z l / 4) - T l l / 8 := by
    intro z l
    rw [hX]
    dsimp only
    rw [show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring, add_re,
      re_ofReal_mul, re_ofReal_mul, re_hermitianOfImag, re_hermitianOfImag, hEre, hEre]
    field_simp
    ring
  have hfac : ∀ m : J → ℤ, ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ i, ∀ z ∈ D.W i,
      c i (z + latticePoint b m) = a * Complex.exp (X z (latticePoint b m)) * c i z := by
    intro m
    refine D.exists_factor c hcd hc0 hcG m ?_ ?_
    · exact ((differentiable_hermitianOfImag E _).const_mul _).add_const _
    · intro i z hz
      have hzl : z + latticePoint b m ∈ D.W i := (D.mem_W_add i m z).2 hz
      refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 ?_
      rw [hcn i _ hzl, mul_pow, hcn i z hz, Complex.norm_exp, ← Real.exp_nat_mul,
        ← Real.exp_add, hXre]
      congr 1
      have h1 : φ i (z + latticePoint b m) = φ i z := hφper i m z
      have h2 : ψ (z + latticePoint b m) = ψ z := hψp m z
      simp only [hp, hQ, h1, h2, map_add, add_apply,
        smul_apply, smul_eq_mul]
      rw [hTs (latticePoint b m) z]
      push_cast
      ring
  choose a ha hlaw using hfac
  -- integrality of `E` on the lattice
  have hint : ∀ m m' : J → ℤ, ∃ n : ℤ, E (latticePoint b m) (latticePoint b m') = n := by
    intro m m'
    obtain ⟨i, hi⟩ := D.exists_mem_W 0
    have h1 : (0 : V) + latticePoint b m ∈ D.W i := (D.mem_W_add i m 0).2 hi
    have h2 : (0 : V) + latticePoint b m' ∈ D.W i := (D.mem_W_add i m' 0).2 hi
    have e1 := hlaw m' i _ h1
    have e2 := hlaw m i _ h2
    rw [hlaw m i 0 hi, add_right_comm, e2, hlaw m' i 0 hi] at e1
    have hne : a m * a m' * c i 0 ≠ 0 := mul_ne_zero (mul_ne_zero
      (norm_ne_zero_iff.1 (by rw [ha]; exact one_ne_zero))
      (norm_ne_zero_iff.1 (by rw [ha]; exact one_ne_zero))) (hc0 i 0 hi)
    have e3 : Complex.exp (X (0 + latticePoint b m) (latticePoint b m') + X 0 (latticePoint b m) -
        (X (0 + latticePoint b m') (latticePoint b m) + X 0 (latticePoint b m'))) = 1 := by
      rw [Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _),
        Complex.exp_add (X (0 + latticePoint b m) (latticePoint b m')) (X 0 (latticePoint b m)),
        Complex.exp_add (X (0 + latticePoint b m') (latticePoint b m)) (X 0 (latticePoint b m'))]
      apply mul_left_cancel₀ hne
      linear_combination -e1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 e3
    have hs := hermitianOfImag_sub_swap E hEanti hEI (latticePoint b m) (latticePoint b m')
    have hPR : X (0 + latticePoint b m) (latticePoint b m') + X 0 (latticePoint b m) -
        (X (0 + latticePoint b m') (latticePoint b m) + X 0 (latticePoint b m')) =
          2 * Real.pi * I * E (latticePoint b m) (latticePoint b m') := by
      simp only [hX, zero_add, hermitianOfImag_zero_left, mul_zero]
      linear_combination (Real.pi : ℂ) * hs
    have hc2 : (2 * Real.pi * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero]
    refine ⟨n, ?_⟩
    have : ((E (latticePoint b m) (latticePoint b m') : ℝ) : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ hc2
      rw [← hPR, hn]
      ring
    exact_mod_cast this
  exact ⟨c, E, hcd, hc0, hcG, hEalt, hEI, hint, fun m => ⟨a m, ha m, hlaw m⟩⟩

end PeriodicCocycle

end Langlands.Analysis.SeveralComplex
