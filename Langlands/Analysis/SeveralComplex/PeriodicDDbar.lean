import Langlands.Analysis.SeveralComplex.LeviForm
import Langlands.Analysis.PeriodicFourier

/-! # Periodic potentials for closed `(1,1)`-forms

Let `V` be a finite-dimensional complex normed space and `Λ ⊂ V` the lattice spanned by a real
basis `b`. A smooth `Λ`-periodic family `Θ` of real bilinear forms on `V` that is symmetric,
invariant under multiplication by `i` and satisfies the cyclic identity of
`leviForm_cyclic` (for instance, a family that is locally the Levi form of `C³` functions) is
the Levi form of a smooth `Λ`-periodic real function up to a constant form: there is `ψ`
with `Θ z = leviForm ψ z + Θ₀`. In the language of differential forms, a closed real
`(1,1)`-form on the complex torus `V / Λ` differs from a translation-invariant form by
`i ∂∂̄ ψ`.

The proof is by Fourier series (`Langlands.Analysis.PeriodicFourier`). For a frequency
`n ≠ 0` with linear form `λ = freq b n`, the cyclic identity forces the `n`-th coefficient
`B` of `Θ` to be a multiple of `K_λ(a, b) = λ(a) λ(b) + λ(i a) λ(i b)`
(`exists_eq_mul_kForm`), and `K_λ` is exactly the Fourier symbol of the Levi form of
`e^{2π i λ}`, up to the factor `-4π²`. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Complex Module
open Langlands.Analysis.PeriodicFourier
open scoped ContDiff

namespace Langlands.Analysis.SeveralComplex

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The real symmetric form `K_λ(a, b) = λ(a) λ(b) + λ(i a) λ(i b)` of a real linear form `λ`. -/
def kForm (lam : V →ₗ[ℝ] ℝ) (a b : V) : ℝ :=
  lam a * lam b + lam (I • a) * lam (I • b)

theorem kForm_self_nonneg (lam : V →ₗ[ℝ] ℝ) (a : V) : 0 ≤ kForm lam a a := by
  unfold kForm
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem I_smul_I_smul (v : V) : I • I • v = -v := by
  rw [smul_smul, I_mul_I, neg_one_smul]

/-- **Fourier coefficients of a closed `(1,1)`-form.** Let `λ ≠ 0` be a real linear form and
`B` a complex-valued real bilinear form, symmetric and invariant under multiplication of both
arguments by `i`, with
`λ(c) B(i a, b) + λ(a) B(i b, c) + λ(b) B(i c, a) = 0` for all `a, b, c`. Then `B` is a
multiple of `K_λ`. -/
theorem exists_eq_mul_kForm (lam : V →ₗ[ℝ] ℝ) (hlam : lam ≠ 0) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℂ)
    (hsymm : ∀ a b, B a b = B b a) (hI : ∀ a b, B (I • a) (I • b) = B a b)
    (hcyc : ∀ a b c, (lam c : ℂ) * B (I • a) b + (lam a : ℂ) * B (I • b) c +
      (lam b : ℂ) * B (I • c) a = 0) :
    ∃ s : ℂ, ∀ a b, B a b = s * kForm lam a b := by
  have hII : ∀ v : V, lam (I • I • v) = -lam v := fun v => by rw [I_smul_I_smul, map_neg]
  have hIr : ∀ (r : ℝ) (v : V), I • (r • v) = r • (I • v) := fun r v => smul_comm I r v
  -- a vector `c0` with `λ c0 = 1` and `λ (i c0) = 0`
  obtain ⟨c0, hc1, hc2⟩ : ∃ c0 : V, lam c0 = 1 ∧ lam (I • c0) = 0 := by
    obtain ⟨v, hv⟩ : ∃ v, lam v ≠ 0 :=
      not_forall.mp fun h : ∀ v, lam v = 0 => hlam (LinearMap.ext h)
    have hd : lam v ^ 2 + lam (I • v) ^ 2 ≠ 0 := by positivity
    refine ⟨(lam v / (lam v ^ 2 + lam (I • v) ^ 2)) • v +
      (lam (I • v) / (lam v ^ 2 + lam (I • v) ^ 2)) • (I • v), ?_, ?_⟩
    · simp only [map_add, map_smul, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hd]
      ring
    · simp only [smul_add, hIr, map_add, map_smul, smul_eq_mul, hII]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_zero_iff]
      left
      ring
  -- the projection onto the complex hyperplane `H = {λ = 0, λ ∘ i = 0}`
  obtain ⟨f, hf⟩ : ∃ f : V → V, ∀ a, f a = a - lam a • c0 + lam (I • a) • (I • c0) :=
    ⟨_, fun _ => rfl⟩
  have hdec : ∀ a, a = f a + lam a • c0 - lam (I • a) • (I • c0) := by
    intro a
    rw [hf]
    abel
  have hf1 : ∀ a, lam (f a) = 0 := by
    intro a
    rw [hf]
    simp only [map_add, map_sub, map_smul, smul_eq_mul, hc1, hc2]
    ring
  have hf2 : ∀ a, lam (I • f a) = 0 := by
    intro a
    rw [hf]
    simp only [smul_add, smul_sub, hIr, map_add, map_sub, map_smul, smul_eq_mul, hc2, hII, hc1]
    ring
  -- `B` vanishes on `H × H`
  have hK1 : ∀ a b, lam a = 0 → lam (I • a) = 0 → lam b = 0 → lam (I • b) = 0 →
      B (I • a) b = 0 := by
    intro a b ha _ hb _
    have h := hcyc a b c0
    rw [hc1, ha, hb] at h
    simpa using h
  have hK2 : ∀ a b, lam a = 0 → lam (I • a) = 0 → lam b = 0 → lam (I • b) = 0 →
      B a b = 0 := by
    intro a b ha ha' hb hb'
    have h := hK1 (-(I • a)) b (by rw [map_neg, ha', neg_zero])
      (by rw [smul_neg, map_neg, hII, ha, neg_neg]) hb hb'
    rwa [smul_neg, I_smul_I_smul, neg_neg] at h
  -- `B(c0, h) = 0` and `B(i c0, h) = 0` for `h ∈ H`
  have hK3 : ∀ a, lam a = 0 → lam (I • a) = 0 → B c0 a = 0 := by
    intro a ha _
    have h := hcyc a c0 (I • c0)
    rw [hc2, ha, hc1, I_smul_I_smul] at h
    simpa using h
  have hK4 : ∀ a, lam a = 0 → lam (I • a) = 0 → B (I • c0) a = 0 := by
    intro a ha ha'
    rw [← hI, I_smul_I_smul, map_neg, LinearMap.neg_apply,
      hK3 (I • a) ha' (by rw [hII, ha, neg_zero]), neg_zero]
  -- hence `B(h, ·) = 0` for `h ∈ H`
  have hK : ∀ a w, lam a = 0 → lam (I • a) = 0 → B a w = 0 := by
    intro a w ha ha'
    rw [hdec w]
    simp only [map_add, map_sub, map_smul, hK2 a (f w) ha ha' (hf1 w) (hf2 w), hsymm a c0,
      hK3 a ha ha', hsymm a (I • c0), hK4 a ha ha', smul_zero, add_zero, sub_zero]
  have hK5 : B c0 (I • c0) = 0 := by
    have h : B c0 (I • c0) = -B c0 (I • c0) := by
      conv_lhs => rw [← hI, I_smul_I_smul]
      rw [map_neg, hsymm (I • c0) c0]
    linear_combination h / 2
  have e1 : ∀ w, B w c0 = lam w * B c0 c0 := by
    intro w
    conv_lhs => rw [hdec w]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, hK _ c0 (hf1 w) (hf2 w), hsymm (I • c0) c0, hK5, Complex.real_smul]
    ring
  have e2 : ∀ w, B w (I • c0) = -(lam (I • w) * B c0 c0) := by
    intro w
    conv_lhs => rw [hdec w]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, hK _ (I • c0) (hf1 w) (hf2 w), hK5, hI c0 c0, Complex.real_smul]
    ring
  refine ⟨B c0 c0, fun a b => ?_⟩
  conv_lhs => rw [hdec a]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, hK _ b (hf1 a) (hf2 a), Complex.real_smul]
  rw [hsymm c0 b, hsymm (I • c0) b, e1 b, e2 b, kForm]
  push_cast
  ring

end Algebra

section Calculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of `w ↦ Φ w y` for a differentiable family of linear maps. -/
theorem fderiv_apply_const_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : V → V →L[ℝ] G} {z : V} (hΦ : DifferentiableAt ℝ Φ z) (y c : V) :
    fderiv ℝ (fun w => Φ w y) z c = fderiv ℝ Φ z c y := by
  rw [(hΦ.hasFDerivAt.clm_apply (hasFDerivAt_const y z)).fderiv]
  simp

/-- The derivative of the complexification of a real function. -/
theorem fderiv_ofReal_apply {f : V → ℝ} {z : V} (hf : DifferentiableAt ℝ f z) (c : V) :
    fderiv ℝ (fun w => (f w : ℂ)) z c = (fderiv ℝ f z c : ℂ) := by
  have h := (ofRealCLM.hasFDerivAt (x := f z)).comp z hf.hasFDerivAt
  rw [show (fun w => (f w : ℂ)) = ofRealCLM ∘ f from rfl, h.fderiv]
  simp

theorem contDiff_fderiv_fderiv {u : V → F} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ u)) :=
  (contDiff_infty_iff_fderiv.1 (contDiff_infty_iff_fderiv.1 hu).2).2

theorem continuous_leviForm_apply {u : V → F} (hu : ContDiff ℝ ∞ u) (x y : V) :
    Continuous fun z => leviForm u z x y := by
  simp only [leviForm_apply]
  have h := (contDiff_fderiv_fderiv hu).continuous
  exact ((h.clm_apply continuous_const).clm_apply continuous_const).add
    ((h.clm_apply continuous_const).clm_apply continuous_const)

variable {J : Type*} [Fintype J]

theorem isPeriodic_leviForm {b : Basis J ℝ V} {u : V → F} (hu : IsPeriodic b u) :
    IsPeriodic b (leviForm u) := by
  intro m z
  simp only [leviForm, isPeriodic_fderiv (isPeriodic_fderiv hu) m z]

end Calculus

section Fourier

variable {J : Type*} [Fintype J] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable (μ : Measure (J → Circle)) [IsFiniteMeasure μ] [DecidableEq J] [μ.IsMulLeftInvariant]

/-- The derivative rule for the complexification of a smooth periodic real function. -/
theorem coeff_fderiv_ofReal (b : Basis J ℝ V) {f : V → ℝ} (hp : IsPeriodic b f)
    (hs : ContDiff ℝ ∞ f) (c : V) (n : J → ℤ) :
    coeff μ b (fun z => ((fderiv ℝ f z c : ℝ) : ℂ)) n =
      -(2 * Real.pi * I * freq b n c) * coeff μ b (fun z => (f z : ℂ)) n := by
  have hs' : ContDiff ℝ ∞ (fun z => (f z : ℂ)) := ofRealCLM.contDiff.comp hs
  have h : (fun z => ((fderiv ℝ f z c : ℝ) : ℂ)) = fun z => fderiv ℝ (fun w => (f w : ℂ)) z c := by
    funext z
    rw [fderiv_ofReal_apply (hs.differentiable (by simp) z)]
  rw [h]
  exact coeff_fderiv μ b (hp.comp (fun x : ℝ => (x : ℂ))) hs' c n

/-- Fourier coefficients of second derivatives. -/
theorem coeff_fderiv_fderiv (b : Basis J ℝ V) {g : V → ℂ} (hp : IsPeriodic b g)
    (hs : ContDiff ℝ ∞ g) (x y : V) (n : J → ℤ) :
    coeff μ b (fun z => fderiv ℝ (fderiv ℝ g) z x y) n =
      -(4 * Real.pi ^ 2 * freq b n x * freq b n y) * coeff μ b g n := by
  have hs1 : ContDiff ℝ ∞ (fderiv ℝ g) := (contDiff_infty_iff_fderiv.1 hs).2
  have hsy : ContDiff ℝ ∞ (fun w => fderiv ℝ g w y) := hs1.clm_apply contDiff_const
  have h : (fun z => fderiv ℝ (fderiv ℝ g) z x y) =
      fun z => fderiv ℝ (fun w => fderiv ℝ g w y) z x := by
    funext z
    rw [fderiv_apply_const_eq (hs1.differentiable (by simp) z)]
  rw [h, coeff_fderiv μ b (isPeriodic_fderiv_apply hp y) hsy, coeff_fderiv μ b hp hs]
  linear_combination (4 * (Real.pi : ℂ) ^ 2 * (freq b n x : ℂ) * (freq b n y : ℂ) *
    coeff μ b g n) * I_mul_I

/-- **Fourier coefficients of a Levi form**: the symbol of the Levi form at the frequency `n`
is `-4π² K_λ` with `λ = freq b n`. -/
theorem coeff_leviForm (b : Basis J ℝ V) {g : V → ℂ} (hp : IsPeriodic b g)
    (hs : ContDiff ℝ ∞ g) (x y : V) (n : J → ℤ) :
    coeff μ b (fun z => leviForm g z x y) n =
      -(4 * Real.pi ^ 2 * kForm (freq b n) x y) * coeff μ b g n := by
  have h2 := (contDiff_fderiv_fderiv hs).continuous
  have hc : ∀ x y : V, Continuous fun z => fderiv ℝ (fderiv ℝ g) z x y := fun x y =>
    (h2.clm_apply continuous_const).clm_apply continuous_const
  have hper2 : IsPeriodic b (fderiv ℝ (fderiv ℝ g)) := isPeriodic_fderiv (isPeriodic_fderiv hp)
  simp only [leviForm_apply]
  rw [coeff_add μ b (hper2.comp (fun T => T x y)) (hper2.comp (fun T => T (I • x) (I • y)))
    (hc x y) (hc _ _), coeff_fderiv_fderiv μ b hp hs, coeff_fderiv_fderiv μ b hp hs]
  unfold kForm
  push_cast
  ring

/-- The periodic `∂∂̄`-lemma for a fixed finite left-invariant measure on the torus that is
positive on open sets. -/
theorem exists_periodic_leviForm_add_const_aux [μ.IsOpenPosMeasure] (b : Basis J ℝ V)
    {Θ : V → V →L[ℝ] V →L[ℝ] ℝ} (hΘ : ContDiff ℝ ∞ Θ) (hper : IsPeriodic b Θ)
    (hsymm : ∀ z a a', Θ z a a' = Θ z a' a) (hI : ∀ z a a', Θ z (I • a) (I • a') = Θ z a a')
    (hcyc : ∀ z a a' c, fderiv ℝ (fun w => Θ w (I • a) a') z c +
      fderiv ℝ (fun w => Θ w (I • a') c) z a + fderiv ℝ (fun w => Θ w (I • c) a) z a' = 0) :
    ∃ ψ : V → ℝ, ContDiff ℝ ∞ ψ ∧ IsPeriodic b ψ ∧
      ∀ z, Θ z = leviForm ψ z + (Θ 0 - leviForm ψ 0) := by
  have : FiniteDimensional ℝ V := Module.Finite.of_basis b
  -- the scalar components `z ↦ Θ z a a'`
  have hθs : ∀ a a', ContDiff ℝ ∞ (fun z => Θ z a a') := fun a a' =>
    (hΘ.clm_apply contDiff_const).clm_apply contDiff_const
  have hθp : ∀ a a', IsPeriodic b (fun z => Θ z a a') := fun a a' => hper.comp (fun T => T a a')
  have hθcs : ∀ a a', ContDiff ℝ ∞ (fun z => (Θ z a a' : ℂ)) := fun a a' =>
    ofRealCLM.contDiff.comp (hθs a a')
  have hθcp : ∀ a a', IsPeriodic b (fun z => (Θ z a a' : ℂ)) := fun a a' =>
    hper.comp (fun T => (T a a' : ℂ))
  have hθcc : ∀ a a', Continuous (fun z => (Θ z a a' : ℂ)) := fun a a' => (hθcs a a').continuous
  have hμ : 0 < μ.real univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (IsOpen.measure_ne_zero μ isOpen_univ univ_nonempty)
      (measure_ne_top μ univ)
  have hμc : (μ.real univ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ.ne'
  -- the Fourier coefficients of `Θ`
  obtain ⟨Bc, hBc⟩ : ∃ Bc : (J → ℤ) → V → V → ℂ,
      ∀ n a a', Bc n a a' = coeff μ b (fun z => (Θ z a a' : ℂ)) n := ⟨_, fun _ _ _ => rfl⟩
  have hBlin : ∀ n, ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℂ, ∀ a a', B a a' = Bc n a a' := by
    intro n
    refine ⟨LinearMap.mk₂ ℝ (Bc n) ?_ ?_ ?_ ?_, fun _ _ => rfl⟩
    · intro a₁ a₂ a'
      simp only [hBc]
      have h : (fun z => (Θ z (a₁ + a₂) a' : ℂ)) =
          fun z => (Θ z a₁ a' : ℂ) + (Θ z a₂ a' : ℂ) := by
        funext z
        simp
      rw [h, coeff_add μ b (hθcp _ _) (hθcp _ _) (hθcc _ _) (hθcc _ _)]
    · intro r a a'
      simp only [hBc]
      have h : (fun z => (Θ z (r • a) a' : ℂ)) = fun z => (r : ℂ) * (Θ z a a' : ℂ) := by
        funext z
        simp
      rw [h, coeff_const_mul, Complex.real_smul]
    · intro a a'₁ a'₂
      simp only [hBc]
      have h : (fun z => (Θ z a (a'₁ + a'₂) : ℂ)) =
          fun z => (Θ z a a'₁ : ℂ) + (Θ z a a'₂ : ℂ) := by
        funext z
        simp
      rw [h, coeff_add μ b (hθcp _ _) (hθcp _ _) (hθcc _ _) (hθcc _ _)]
    · intro r a a'
      simp only [hBc]
      have h : (fun z => (Θ z a (r • a') : ℂ)) = fun z => (r : ℂ) * (Θ z a a' : ℂ) := by
        funext z
        simp
      rw [h, coeff_const_mul, Complex.real_smul]
  have hBsymm : ∀ n a a', Bc n a a' = Bc n a' a := by
    intro n a a'
    rw [hBc, hBc]
    congr 1
    funext z
    rw [hsymm z a a']
  have hBI : ∀ n a a', Bc n (I • a) (I • a') = Bc n a a' := by
    intro n a a'
    rw [hBc, hBc]
    congr 1
    funext z
    rw [hI z a a']
  -- the cyclic identity for the coefficients
  have hBcyc : ∀ n a a' c, (freq b n c : ℂ) * Bc n (I • a) a' + (freq b n a : ℂ) * Bc n (I • a') c +
      (freq b n a' : ℂ) * Bc n (I • c) a = 0 := by
    intro n a a' c
    have hD : ∀ x y w, coeff μ b (fun z => ((fderiv ℝ (fun w' => Θ w' x y) z w : ℝ) : ℂ)) n =
        -(2 * Real.pi * I * freq b n w) * Bc n x y := by
      intro x y w
      rw [hBc]
      exact coeff_fderiv_ofReal μ b (hθp x y) (hθs x y) w n
    have hDp : ∀ x y w, IsPeriodic b (fun z => ((fderiv ℝ (fun w' => Θ w' x y) z w : ℝ) : ℂ)) :=
      fun x y w => (isPeriodic_fderiv_apply (hθp x y) w).comp (fun t : ℝ => (t : ℂ))
    have hDc : ∀ x y w, Continuous (fun z => ((fderiv ℝ (fun w' => Θ w' x y) z w : ℝ) : ℂ)) :=
      fun x y w => continuous_ofReal.comp
        (((hθs x y).continuous_fderiv (by simp)).clm_apply continuous_const)
    have hsum : (fun z => ((fderiv ℝ (fun w => Θ w (I • a) a') z c : ℝ) : ℂ) +
        ((fderiv ℝ (fun w => Θ w (I • a') c) z a : ℝ) : ℂ) +
        ((fderiv ℝ (fun w => Θ w (I • c) a) z a' : ℝ) : ℂ)) = fun _ => (0 : ℂ) := by
      funext z
      rw [← ofReal_add, ← ofReal_add, hcyc z a a' c, ofReal_zero]
    have h0 : coeff μ b (fun _ : V => (0 : ℂ)) n = 0 := by
      simpa using coeff_const_mul μ b 0 (fun _ : V => (0 : ℂ)) n
    have hz : coeff μ b (fun z => ((fderiv ℝ (fun w => Θ w (I • a) a') z c : ℝ) : ℂ) +
        ((fderiv ℝ (fun w => Θ w (I • a') c) z a : ℝ) : ℂ) +
        ((fderiv ℝ (fun w => Θ w (I • c) a) z a' : ℝ) : ℂ)) n = 0 := by
      rw [hsum, h0]
    rw [coeff_add μ b ((hDp (I • a) a' c).add (hDp (I • a') c a)) (hDp (I • c) a a')
      ((hDc (I • a) a' c).add (hDc (I • a') c a)) (hDc (I • c) a a'),
      coeff_add μ b (hDp (I • a) a' c) (hDp (I • a') c a) (hDc (I • a) a' c) (hDc (I • a') c a),
      hD (I • a) a' c, hD (I • a') c a, hD (I • c) a a'] at hz
    have h2π : (-(2 * Real.pi * I) : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero]
    have h2 : (-(2 * Real.pi * I) : ℂ) * ((freq b n c : ℂ) * Bc n (I • a) a' +
        (freq b n a : ℂ) * Bc n (I • a') c + (freq b n a' : ℂ) * Bc n (I • c) a) = 0 := by
      linear_combination hz
    exact (mul_eq_zero.1 h2).resolve_left h2π
  -- the scalar multiplier `s(n)` of `K_λ`
  obtain ⟨S, hS⟩ : ∃ S : (J → ℤ) → ℂ, ∀ n, S n =
      (∑ j, Bc n (b j) (b j)) / ((∑ j, kForm (freq b n) (b j) (b j) : ℝ) : ℂ) :=
    ⟨_, fun _ => rfl⟩
  have hnz : ∀ n : J → ℤ, n ≠ 0 → ∃ j, n j ≠ 0 := by
    intro n hn
    exact not_forall.mp fun h : ∀ j, n j = 0 => hn (funext h)
  have hD1 : ∀ n : J → ℤ, n ≠ 0 → 1 ≤ ∑ j, kForm (freq b n) (b j) (b j) := by
    intro n hn
    obtain ⟨j, hj⟩ := hnz n hn
    have h1 : (1 : ℝ) ≤ |(n j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    calc (1 : ℝ) ≤ |(n j : ℝ)| ^ 2 := one_le_pow₀ h1
      _ ≤ kForm (freq b n) (b j) (b j) := by
        unfold kForm
        rw [freq_basis, sq_abs]
        nlinarith [mul_self_nonneg (freq b n (I • b j))]
      _ ≤ ∑ j, kForm (freq b n) (b j) (b j) :=
        Finset.single_le_sum (fun i _ => kForm_self_nonneg _ _) (Finset.mem_univ j)
  have hD0 : ∑ j, kForm (freq b (0 : J → ℤ)) (b j) (b j) = 0 := by
    simp [kForm, freq_apply]
  have hstruct : ∀ n : J → ℤ, n ≠ 0 → ∀ a a', Bc n a a' = S n * kForm (freq b n) a a' := by
    intro n hn
    obtain ⟨B, hB⟩ := hBlin n
    have hlam : freq b n ≠ 0 := by
      obtain ⟨j, hj⟩ := hnz n hn
      intro h
      apply hj
      have := freq_basis b n j
      rw [h, LinearMap.zero_apply] at this
      exact_mod_cast this.symm
    obtain ⟨s, hs⟩ := exists_eq_mul_kForm (freq b n) hlam B
      (fun a a' => by rw [hB, hB]; exact hBsymm n a a')
      (fun a a' => by rw [hB, hB]; exact hBI n a a')
      (fun a a' c => by simp only [hB]; exact hBcyc n a a' c)
    have hSn : S n = s := by
      have hsum : ∑ j, Bc n (b j) (b j) =
          s * ((∑ j, kForm (freq b n) (b j) (b j) : ℝ) : ℂ) := by
        rw [ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hB, hs]
      have hne : ((∑ j, kForm (freq b n) (b j) (b j) : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.2 (zero_lt_one.trans_le (hD1 n hn)).ne'
      rw [hS, hsum, mul_div_assoc, div_self hne, mul_one]
    intro a a'
    rw [← hB, hs, hSn]
  have hSbound : ∀ n, ‖S n‖ ≤ ∑ j, ‖Bc n (b j) (b j)‖ := by
    intro n
    rw [hS]
    by_cases hn : n = 0
    · subst hn
      rw [hD0, ofReal_zero, div_zero, norm_zero]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    · rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le (hD1 n hn))]
      exact (div_le_self (norm_nonneg _) (hD1 n hn)).trans (norm_sum_le _ _)
  -- the Fourier coefficients of the potential
  have hK : (4 * (Real.pi : ℂ) ^ 2 * (μ.real univ : ℂ)) ≠ 0 := by
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (pow_ne_zero 2 hπ)) hμc
  obtain ⟨cc, hcc⟩ : ∃ cc : (J → ℤ) → ℂ,
      ∀ m, cc m = -S (-m) / (4 * (Real.pi : ℂ) ^ 2 * (μ.real univ : ℂ)) := ⟨_, fun _ => rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ‖(4 * (Real.pi : ℂ) ^ 2 * (μ.real univ : ℂ))‖ := ⟨_, rfl⟩
  have hκpos : 0 < κ := by
    rw [hκ]
    exact norm_pos_iff.2 hK
  have hcc_rd : RapidDecay cc := by
    intro k
    have hsj : ∀ j, Summable fun m : J → ℤ => ‖m‖ ^ k * ‖Bc (-m) (b j) (b j)‖ := by
      intro j
      have h := summable_pow_mul_norm_coeff μ b (hθcp (b j) (b j)) (hθcs (b j) (b j)) k
      refine (h.comp_injective neg_injective).congr fun m => ?_
      simp only [Function.comp_apply, norm_neg, hBc]
    have hsum := (summable_sum fun j (_ : j ∈ Finset.univ) => hsj j).mul_left κ⁻¹
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hsum
    calc ‖m‖ ^ k * ‖cc m‖ = κ⁻¹ * (‖m‖ ^ k * ‖S (-m)‖) := by
          rw [hcc, norm_div, norm_neg, ← hκ]
          ring
      _ ≤ κ⁻¹ * (‖m‖ ^ k * ∑ j, ‖Bc (-m) (b j) (b j)‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hSbound _) (by positivity)) (inv_nonneg.2 hκpos.le)
      _ = κ⁻¹ * ∑ j, ‖m‖ ^ k * ‖Bc (-m) (b j) (b j)‖ := by rw [Finset.mul_sum]
  have hψs : ContDiff ℝ ∞ (synth b cc) := contDiff_synth b hcc_rd
  have hψp : IsPeriodic b (synth b cc) := isPeriodic_synth b cc
  have hψc : ∀ n, 4 * (Real.pi : ℂ) ^ 2 * coeff μ b (synth b cc) n = -S n := by
    intro n
    rw [coeff_synth μ b hcc_rd n, hcc, neg_neg]
    field_simp
  have hLc : ∀ x y, Continuous fun z => leviForm (synth b cc) z x y :=
    fun x y => continuous_leviForm_apply hψs x y
  have hLp : ∀ x y, IsPeriodic b fun z => leviForm (synth b cc) z x y :=
    fun x y => (isPeriodic_leviForm hψp).comp (fun T => T x y)
  -- `Θ - L ψ` is constant, componentwise
  have hconst : ∀ x y z, (Θ z x y : ℂ) - leviForm (synth b cc) z x y =
      (Θ 0 x y : ℂ) - leviForm (synth b cc) 0 x y := by
    intro x y
    have hgp : IsPeriodic b (fun z => (Θ z x y : ℂ) - leviForm (synth b cc) z x y) :=
      (hθcp x y).sub (hLp x y)
    have hgc : Continuous (fun z => (Θ z x y : ℂ) - leviForm (synth b cc) z x y) :=
      (hθcc x y).sub (hLc x y)
    have hgn : ∀ n, n ≠ 0 →
        coeff μ b (fun z => (Θ z x y : ℂ) - leviForm (synth b cc) z x y) n = 0 := by
      intro n hn
      rw [coeff_sub μ b (hθcp x y) (hLp x y) (hθcc x y) (hLc x y),
        coeff_leviForm μ b hψp hψs, ← hBc n x y, hstruct n hn]
      linear_combination ((kForm (freq b n) x y : ℝ) : ℂ) * hψc n
    obtain ⟨C, hC⟩ : ∃ C : ℂ, C = coeff μ b
        (fun z => (Θ z x y : ℂ) - leviForm (synth b cc) z x y) 0 / (μ.real univ : ℂ) :=
      ⟨_, rfl⟩
    have hcoef : ∀ n, coeff μ b
        (fun z => ((Θ z x y : ℂ) - leviForm (synth b cc) z x y) - C) n = 0 := by
      intro n
      rw [coeff_sub μ b hgp (isPeriodic_const b C) hgc continuous_const n, coeff_const μ b C n]
      by_cases hn : n = 0
      · subst hn
        simp only [↓reduceIte]
        rw [hC]
        field_simp
        ring
      · simp only [hn, ↓reduceIte]
        rw [hgn n hn, sub_zero]
    have hzero := eq_zero_of_coeff_eq_zero μ b (hgp.sub (isPeriodic_const b C))
      (hgc.sub continuous_const) hcoef
    intro z
    have h1 := congrFun hzero z
    have h2 := congrFun hzero 0
    simp only [Pi.zero_apply, sub_eq_zero] at h1 h2
    rw [h1, h2]
  -- take real parts
  refine ⟨fun z => reCLM (synth b cc z), reCLM.contDiff.comp hψs,
    hψp.comp (fun t => reCLM t), fun z => ?_⟩
  ext x y
  have hcd : ∀ w, ContDiffAt ℝ 2 (synth b cc) w := fun w => contDiffAt_infty.1 hψs.contDiffAt 2
  have h1 := leviForm_comp_clm reCLM (hcd z) x y
  have h2 := leviForm_comp_clm reCLM (hcd 0) x y
  have h3 := congrArg re (hconst x y z)
  simp only [sub_re, ofReal_re] at h3
  simp only [FunLike.coe_add, FunLike.coe_sub, Pi.add_apply,
    Pi.sub_apply]
  rw [h1, h2]
  simp only [reCLM_apply]
  linarith

end Fourier

section Main

variable {J : Type*} [Fintype J] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **Periodic `∂∂̄`-lemma.** Let `b` be a real basis of a complex normed space `V` (so `V`
is finite-dimensional) and `Θ` a smooth family of real bilinear forms on `V`, periodic under
the lattice spanned by `b`, symmetric, invariant under multiplication by `i`, and satisfying
the cyclic identity `D_c Θ(i a, a') + D_a Θ(i a', c) + D_{a'} Θ(i c, a) = 0`. Then `Θ` is
the Levi form of a smooth periodic real function up to the constant form
`Θ 0 - leviForm ψ 0`. -/
theorem exists_periodic_leviForm_add_const (b : Basis J ℝ V)
    {Θ : V → V →L[ℝ] V →L[ℝ] ℝ} (hΘ : ContDiff ℝ ∞ Θ) (hper : IsPeriodic b Θ)
    (hsymm : ∀ z a a', Θ z a a' = Θ z a' a) (hI : ∀ z a a', Θ z (I • a) (I • a') = Θ z a a')
    (hcyc : ∀ z a a' c, fderiv ℝ (fun w => Θ w (I • a) a') z c +
      fderiv ℝ (fun w => Θ w (I • a') c) z a + fderiv ℝ (fun w => Θ w (I • c) a) z a' = 0) :
    ∃ ψ : V → ℝ, ContDiff ℝ ∞ ψ ∧ IsPeriodic b ψ ∧
      ∀ z, Θ z = leviForm ψ z + (Θ 0 - leviForm ψ 0) := by
  classical
  exact exists_periodic_leviForm_add_const_aux
    (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (J → Circle)))
    b hΘ hper hsymm hI hcyc

/-- The periodic `∂∂̄`-lemma for a family of forms that is locally the Levi form of `C³`
functions. -/
theorem exists_periodic_leviForm_add_const_of_locally (b : Basis J ℝ V)
    {Θ : V → V →L[ℝ] V →L[ℝ] ℝ} (hΘ : ContDiff ℝ ∞ Θ) (hper : IsPeriodic b Θ)
    (hloc : ∀ z, ∃ u : V → ℝ, ContDiffAt ℝ 3 u z ∧ Θ =ᶠ[𝓝 z] leviForm u) :
    ∃ ψ : V → ℝ, ContDiff ℝ ∞ ψ ∧ IsPeriodic b ψ ∧
      ∀ z, Θ z = leviForm ψ z + (Θ 0 - leviForm ψ 0) := by
  refine exists_periodic_leviForm_add_const b hΘ hper (fun z a a' => ?_) (fun z a a' => ?_)
    (fun z a a' c => ?_)
  · obtain ⟨u, hu, he⟩ := hloc z
    rw [he.eq_of_nhds]
    exact leviForm_symm (hu.of_le (by norm_num)) a a'
  · obtain ⟨u, _, he⟩ := hloc z
    rw [he.eq_of_nhds]
    exact leviForm_I_smul u z a a'
  · obtain ⟨u, hu, he⟩ := hloc z
    have e : ∀ x y : V, fderiv ℝ (fun w => Θ w x y) z = fderiv ℝ (fun w => leviForm u w x y) z :=
      fun x y => Filter.EventuallyEq.fderiv_eq (he.mono fun w hw => by simp only [hw])
    rw [e, e, e]
    exact leviForm_cyclic hu a a' c

end Main

end Langlands.Analysis.SeveralComplex
