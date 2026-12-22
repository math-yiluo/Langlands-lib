import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallDensity

/-! # Arthur multipliers on a graded archimedean wall -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors

open Filter
open scoped _root_.Topology ComplexConjugate

/-- A graded constituent including the choices for evaluating epsilon. -/
inductive WallBlock where
  | real (a : ℝˣ) (c : NNReal) (hc : 0 < c) (X : RealBlocks)
  | complex (a : ℂˣ) (c : NNReal) (hc : 0 < c) (X : ComplexBlocks)

namespace WallBlock

def grade : WallBlock → GradedFactor
  | .real a c hc X => X.grade a c hc
  | .complex a c hc X => X.grade a c hc

def dual : WallBlock → WallBlock
  | .real a c hc X => .real a c hc X.dual
  | .complex a c hc X => .complex a c hc X.dual

def density : WallBlock → ℂ → ℂ
  | .real a _ _ X => X.density a
  | .complex a _ _ X => X.density a

theorem arthur_conj (b : WallBlock) (w : ℂ) :
    arthur b.dual.grade (conj w) = conj (arthur b.grade w) := by
  cases b with
  | real a c hc X => exact X.arthur_conj a c hc w
  | complex a c hc X => exact X.arthur_conj a c hc w

theorem compare (b : WallBlock) (w : ℂ)
    (h : b.grade.L.L.denominator (1 + w) ≠ 0)
    (h' : b.dual.grade.L.L.denominator (1 + -w) ≠ 0) :
    arthur b.grade w * arthur b.dual.grade (-w) = b.density w := by
  cases b with
  | real a c hc X => exact X.arthur_mul a c hc w h h'
  | complex a c hc X => exact X.arthur_mul a c hc w h h'

theorem regular (b : WallBlock) {w : ℂ} (hw : w.re = 0) :
    b.grade.L.L.denominator (1 + w) ≠ 0 := by
  cases b with
  | real a c hc X => exact X.regular (by simp [hw])
  | complex a c hc X => exact X.regular (by simp [hw])

theorem analytic (b : WallBlock) {w : ℂ} (hw : w.re = 0) :
    AnalyticAt ℂ (arthur b.grade) w := by
  have he := b.grade.eps.entire
  have hL := b.grade.L.L.entire
  exact ((he.analyticAt w).div
    ((he.comp ((differentiable_const (1 / 2 : ℂ)).add differentiable_id)).analyticAt w)
    (Units.ne_zero _)).mul ((hL.analyticAt w).div
      ((hL.comp ((differentiable_const (1 : ℂ)).add differentiable_id)).analyticAt w)
      (b.regular hw))

end WallBlock

/-- A list of constituents labelled by positive degrees, with repetitions allowed. -/
structure WallSpectrum where
  terms : List (ℕ+ × WallBlock)

namespace WallSpectrum

def real (a : ℝˣ) (c : NNReal) (hc : 0 < c) (xs : List (ℕ+ × RealBlocks)) : WallSpectrum :=
  ⟨xs.map fun x => (x.1, .real a c hc x.2)⟩

def complex (a : ℂˣ) (c : NNReal) (hc : 0 < c) (xs : List (ℕ+ × ComplexBlocks)) : WallSpectrum :=
  ⟨xs.map fun x => (x.1, .complex a c hc x.2)⟩

def dual (S : WallSpectrum) : WallSpectrum :=
  ⟨S.terms.map fun x => (x.1, x.2.dual)⟩

def forward (S : WallSpectrum) (z : ℂ) : ℂ :=
  (S.terms.map fun x => arthur x.2.grade ((x.1.val : ℂ) * z)).prod

def backward (S : WallSpectrum) (z : ℂ) : ℂ := S.dual.forward (-z)

def density (S : WallSpectrum) (z : ℂ) : ℂ :=
  (S.terms.map fun x => x.2.density ((x.1.val : ℂ) * z)).prod

variable (S : WallSpectrum)

theorem forward_cons (i : ℕ+) (b : WallBlock) (z : ℂ) :
    forward ⟨(i,b) :: S.terms⟩ z = arthur b.grade (i.val * z) * S.forward z := rfl

theorem backward_cons (i : ℕ+) (b : WallBlock) (z : ℂ) :
    backward ⟨(i,b) :: S.terms⟩ z =
      arthur b.dual.grade (-(i.val * z)) * S.backward z := by
  rw [← mul_neg]
  rfl

theorem density_cons (i : ℕ+) (b : WallBlock) (z : ℂ) :
    density ⟨(i,b) :: S.terms⟩ z = b.density (i.val * z) * S.density z := rfl

private theorem punctured {f : ℂ → ℂ} (hf : Continuous f) (hi : Function.Injective f) (t : ℂ) :
    Tendsto f (𝓝[≠] t) (𝓝[≠] (f t)) :=
  tendsto_nhdsWithin_iff.mpr ⟨(hf.tendsto t).mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono fun _ h => mt (@hi _ _) h⟩

theorem forward_meromorphic (t : ℂ) : MeromorphicAt S.forward t := by
  rcases S with ⟨xs⟩
  induction xs with
  | nil => exact MeromorphicAt.const 1 t
  | cons x xs ih =>
    exact ((arthur_meromorphic x.2.grade (x.1.val * t)).comp_analyticAt
      (g := fun z : ℂ => x.1.val * z) (by fun_prop)).mul ih

theorem backward_meromorphic (t : ℂ) : MeromorphicAt S.backward t :=
  (S.dual.forward_meromorphic (-t)).comp_analyticAt (g := fun z : ℂ => -z) (by fun_prop)

theorem forward_analytic {t : ℂ} (ht : t.re = 0) : AnalyticAt ℂ S.forward t := by
  rcases S with ⟨xs⟩
  induction xs with
  | nil => exact analyticAt_const
  | cons x xs ih =>
    have h : ((x.1.val : ℂ) * t).re = 0 := by simp [ht]
    exact ((x.2.analytic h).comp (f := fun z : ℂ => x.1.val * z) (by fun_prop)).mul ih

theorem backward_analytic {t : ℂ} (ht : t.re = 0) : AnalyticAt ℂ S.backward t :=
  (S.dual.forward_analytic (t := -t) (by simp [ht])).comp (f := fun z : ℂ => -z) (by fun_prop)

theorem forward_ne (t : ℂ) : ∀ᶠ z in 𝓝[≠] t, S.forward z ≠ 0 := by
  rcases S with ⟨xs⟩
  induction xs with
  | nil => exact Eventually.of_forall fun _ => one_ne_zero
  | cons x xs ih =>
    have hi : (x.1.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr x.1.pos.ne'
    have ht := punctured (f := fun z : ℂ => x.1.val * z) (by fun_prop)
      (mul_right_injective₀ hi) t
    filter_upwards [ht.eventually (arthur_eventually_ne x.2.grade _), ih] with z hz h
    exact mul_ne_zero hz h

theorem backward_ne (t : ℂ) : ∀ᶠ z in 𝓝[≠] t, S.backward z ≠ 0 :=
  (punctured (f := fun z : ℂ => -z) continuous_neg neg_injective t).eventually
    (S.dual.forward_ne (-t))

theorem backward_eq_conj {z : ℂ} (hz : z.re = 0) : S.backward z = conj (S.forward z) := by
  have hc : conj z = -z := by apply Complex.ext <;> simp [hz]
  rcases S with ⟨xs⟩
  induction xs with
  | nil => exact (map_one _).symm
  | cons x xs ih =>
    rcases x with ⟨i,b⟩
    rw [backward_cons ⟨xs⟩ i b, forward_cons ⟨xs⟩ i b, ih, map_mul, ← b.arthur_conj,
      map_mul, map_natCast, hc, mul_neg]

theorem mul_eq_density (t : ℂ) :
    ∀ᶠ z in 𝓝[≠] t, S.forward z * S.backward z = S.density z := by
  rcases S with ⟨xs⟩
  induction xs with
  | nil => exact Eventually.of_forall fun _ => one_mul 1
  | cons x xs ih =>
    rcases x with ⟨i,b⟩
    have hi : (i.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
    have hp := punctured (f := fun z : ℂ => 1 + i.val * z) (by fun_prop)
      (fun _ _ h => mul_left_cancel₀ hi (add_left_cancel h)) t
    have hm := punctured (f := fun z : ℂ => 1 + -(i.val * z)) (by fun_prop)
      (fun _ _ h => mul_left_cancel₀ hi (neg_injective (add_left_cancel h))) t
    filter_upwards [hp.eventually (b.grade.L.L.denominator_eventually_ne_zero _),
      hm.eventually (b.dual.grade.L.L.denominator_eventually_ne_zero _), ih] with z h h' hxs
    rw [forward_cons ⟨xs⟩ i b, backward_cons ⟨xs⟩ i b, density_cons ⟨xs⟩ i b,
      mul_mul_mul_comm, b.compare _ h h', hxs]

theorem density_imaginary {z : ℂ} (hz : z.re = 0) :
    S.density z = (‖S.forward z‖ : ℂ) ^ 2 := by
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    ← S.backward_eq_conj hz]
  rcases S with ⟨xs⟩
  induction xs with
  | nil => exact (one_mul 1).symm
  | cons x xs ih =>
    rcases x with ⟨i,b⟩
    rw [forward_cons ⟨xs⟩ i b, backward_cons ⟨xs⟩ i b, density_cons ⟨xs⟩ i b,
      mul_mul_mul_comm, b.compare _ (b.regular (by simp [hz])) (b.dual.regular (by simp [hz])), ih]

theorem density_meromorphic (t : ℂ) : MeromorphicAt S.density t :=
  ((S.forward_meromorphic t).mul (S.backward_meromorphic t)).congr (S.mul_eq_density t)

theorem density_ne (t : ℂ) : ∀ᶠ z in 𝓝[≠] t, S.density z ≠ 0 := by
  filter_upwards [S.mul_eq_density t, S.forward_ne t, S.backward_ne t] with z h h₁ h₂
  exact h ▸ mul_ne_zero h₁ h₂

theorem cancel (t : ℂ) : ∀ᶠ z in 𝓝[≠] t, S.forward z * S.backward z * (S.density z)⁻¹ = 1 := by
  filter_upwards [S.mul_eq_density t, S.forward_ne t, S.backward_ne t] with z h h₁ h₂
  rw [← h, mul_inv_cancel₀ (mul_ne_zero h₁ h₂)]

end WallSpectrum
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors
