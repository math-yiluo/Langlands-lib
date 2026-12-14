import Langlands.Global.GeneralLinearResidualTwoBlockSpectrum
import Langlands.Analysis.CompactHeightLaplace

/-! # Realizing Hecke scalar differences in arbitrary dimension by height translations -/

noncomputable section

set_option autoImplicit false
open MeasureTheory Langlands.Analysis Langlands.Unramified

namespace Langlands.Global.GeneralLinearResidual

variable {n m : ℕ} {B : Type} [Fintype B] [DecidableEq B] (a : B → ℂˣ)
  {p : ℕ} [Fact p.Prime] (K : PadicField p)
local notation "V" => EuclideanSpace ℝ (Fin m)

/-- Negative Laplace phase for a real height displacement. -/
def heightHeckePhase (z : Fin m → ℂ) (x : V) := Complex.exp (-∑ j, z j * (x j : ℂ))

@[simp] theorem heightHeckePhase_zero (z : Fin m → ℂ) : heightHeckePhase z 0 = 1 := by
  simp [heightHeckePhase]

theorem heightHeckePhase_add (z : Fin m → ℂ) (x y : V) :
    heightHeckePhase z (x + y) = heightHeckePhase z x * heightHeckePhase z y := by
  simp only [heightHeckePhase, PiLp.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib,
    neg_add, Complex.exp_add]

omit [Fintype B] in
theorem heightHeckePhase_sum (z : Fin m → ℂ) (Y : B → V) (s : Finset B) :
    heightHeckePhase z (∑ j ∈ s, Y j) = ∏ j ∈ s, heightHeckePhase z (Y j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, heightHeckePhase_add, ih]

/-- Twist each Satake entry by its height phase. -/
def heightHeckeSpectrum (hn : Fintype.card B = n + 1) (Y : B → V) (z : Fin m → ℂ) : Eigenvalues (n + 1) :=
  ⟨Finset.univ.val.map (fun j => a j * Units.mk0 (heightHeckePhase z (Y j)) (Complex.exp_ne_zero _)),
    by simp [hn]⟩

/-- Constant part of the normalized elementary symmetric coefficient. -/
def heightHeckeWeight (i : Fin (n + 2)) (s : Finset B) : ℂ :=
  (Real.sqrt (K.canonicalTopologicalData.residueCardinality : ℝ) : ℂ) ^
    (i.val * (n + 1 - i.val)) * ∏ j ∈ s, (a j : ℂ)

private theorem elementary_of_map {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (b : ι → ℂˣ) (A : Eigenvalues n) (h : (A : Multiset ℂˣ) = Finset.univ.val.map b) (i : ℕ) :
    elementaryCoefficient A i =
      ∑ s ∈ Finset.univ.powerset.filter (fun s : Finset ι => s.card = i), ∏ j ∈ s, (b j : ℂ) := by
  have he : Eigenvalues.eulerPolynomial A =
      ∏ j, (Polynomial.C (-(b j : ℂ)) * Polynomial.X + 1) := by
    simp [Eigenvalues.eulerPolynomial, h, Multiset.map_map, sub_eq_neg_add]
  rw [elementaryCoefficient, he, Finset.prod_add]
  simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const,
    ← map_prod, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [← Finset.sum_filter, Finset.mul_sum]
  simp only [eq_comm (a := i)]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.prod_neg, (Finset.mem_filter.mp hs).2, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

theorem standardHeckeScalar_heightHeckeSpectrum (hn : Fintype.card B = n + 1)
    (Y : B → V) (i : Fin (n + 2)) (z : Fin m → ℂ) :
    standardHeckeScalar K (heightHeckeSpectrum a hn Y z) i =
      ∑ s ∈ Finset.univ.powerset.filter (fun s : Finset B => s.card = i.val),
        heightHeckeWeight a K i s * heightHeckePhase z (∑ j ∈ s, Y j) := by
  let b (j : B) : ℂˣ := a j * Units.mk0 (heightHeckePhase z (Y j)) (Complex.exp_ne_zero _)
  have he : (heightHeckeSpectrum a hn Y z : Multiset ℂˣ) = Finset.univ.val.map b := rfl
  rw [standardHeckeScalar, elementary_of_map b _ he, Finset.mul_sum]
  simp only [b, Units.val_mul, Finset.prod_mul_distrib, heightHeckePhase_sum,
    heightHeckeWeight, mul_assoc]
  rfl

variable (A : Eigenvalues (n + 1))
section Translates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (Y : B → E)

/-- The sum over subsets translates a test function by the sum of the
selected displacements and subtracts the target eigenvalue times the test. -/
def heightHeckeProfile (i : Fin (n + 2)) (f : E → ℂ) (x : E) : ℂ :=
  (∑ s ∈ Finset.univ.powerset.filter (fun s : Finset B => s.card = i.val),
    heightHeckeWeight a K i s * f (x - ∑ j ∈ s, Y j)) - standardHeckeScalar K A i * f x

omit [DecidableEq B] in
theorem contDiff_heightHeckeProfile (i : Fin (n + 2)) {f : E → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (heightHeckeProfile a K A Y i f) := by
  unfold heightHeckeProfile
  refine (ContDiff.sum fun s _ => contDiff_const.mul ?_).sub (contDiff_const.mul hf)
  exact hf.comp (contDiff_id.sub contDiff_const)

omit [NormedSpace ℝ E] in
private theorem compact_translate {f : E → ℂ} (hs : HasCompactSupport f) (y : E) (w : ℂ) :
    HasCompactSupport (fun x => w * f (x - y)) := by
  simp only [sub_eq_add_neg]
  exact (hs.comp_homeomorph (Homeomorph.addRight (-y))).mul_left (f := fun _ => w)

omit [DecidableEq B] [NormedSpace ℝ E] in
theorem hasCompactSupport_heightHeckeProfile (i : Fin (n + 2)) {f : E → ℂ} (hs : HasCompactSupport f) :
    HasCompactSupport (heightHeckeProfile a K A Y i f) := by
  let u (s : Finset B) (x : E) := heightHeckeWeight a K i s * f (x - ∑ j ∈ s, Y j)
  have h := HasCompactSupport.finset_sum (s := Finset.univ.powerset.filter
    (fun s : Finset B => s.card = i.val)) (f := u) fun s _ => compact_translate hs _ _
  unfold heightHeckeProfile
  simpa only [u, Finset.sum_apply, Pi.sub_def, Pi.mul_def] using
    h.sub (hs.mul_left (f := fun _ => standardHeckeScalar K A i))

end Translates

omit [DecidableEq B] in
theorem heightHeckeProfile_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : B → V) (Φ : V →ₗ[ℝ] E) (i : Fin (n + 2)) (f : E → ℂ) :
    heightHeckeProfile a K A (Φ ∘ Y) i f ∘ Φ = heightHeckeProfile a K A Y i (f ∘ Φ) := by
  funext x
  simp only [heightHeckeProfile, Function.comp_apply, map_sub, map_sum]

private theorem integrable_translate {f : V → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)
    (z : Fin m → ℂ) (w : ℂ) (y : V) : Integrable fun x => heightHeckePhase z x * (w * f (x - y)) := by
  have hk : Continuous (heightHeckePhase z) := by
    unfold heightHeckePhase
    fun_prop
  exact (hk.mul (continuous_const.mul (hf.comp (continuous_id.sub continuous_const)))).integrable_of_hasCompactSupport
    (compact_translate hs y w).mul_left

private theorem integral_translate (f : V → ℂ) (z : Fin m → ℂ) (w : ℂ) (y : V) :
    (∫ x, heightHeckePhase z x * (w * f (x - y))) =
      w * heightHeckePhase z y * ∫ x, heightHeckePhase z x * f x := by
  rw [← integral_sub_right_eq_self (fun x => heightHeckePhase z x * f x) y, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have he : heightHeckePhase z x = heightHeckePhase z y * heightHeckePhase z (x - y) := by
    rw [← heightHeckePhase_add, add_sub_cancel]
  dsimp only
  rw [he]
  ring

private theorem laplace_phase (f : V → ℂ) (z : Fin m → ℂ) :
    compactHeightLaplace f z = ∫ x, heightHeckePhase z x * f x := rfl

/-- The transform of the translated test is multiplied by the difference
between the standard Hecke scalar of the twisted tuple and the target scalar. -/
theorem compactHeightLaplace_heightHeckeProfile (hn : Fintype.card B = n + 1)
    (Y : B → V) (i : Fin (n + 2)) {f : V → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)
    (z : Fin m → ℂ) :
    compactHeightLaplace (heightHeckeProfile a K A Y i f) z =
      (standardHeckeScalar K (heightHeckeSpectrum a hn Y z) i - standardHeckeScalar K A i) *
        compactHeightLaplace f z := by
  let U := Finset.univ.powerset.filter (fun s : Finset B => s.card = i.val)
  let w := heightHeckeWeight a K i
  let y (s : Finset B) := ∑ j ∈ s, Y j
  let b := standardHeckeScalar K A i
  have h₁ (s : Finset B) := integrable_translate hf hs z (w s) (y s)
  have h₂ : Integrable (fun x => heightHeckePhase z x * (b * f x)) :=
    by simpa using integrable_translate hf hs z b 0
  have h₃ : (∫ x, heightHeckePhase z x * (b * f x)) = b * ∫ x, heightHeckePhase z x * f x :=
    by simpa using integral_translate f z b 0
  rw [laplace_phase, laplace_phase, standardHeckeScalar_heightHeckeSpectrum, sub_mul, Finset.sum_mul]
  unfold heightHeckeProfile
  simp only [mul_sub, Finset.mul_sum]
  rw [integral_sub (integrable_finsetSum U (fun s _ => h₁ s)) h₂,
    integral_finsetSum U (fun s _ => h₁ s), h₃]
  exact congrArg (· - b * ∫ x, heightHeckePhase z x * f x)
    (Finset.sum_congr rfl fun s _ => integral_translate f z (w s) (y s))

end Langlands.Global.GeneralLinearResidual
