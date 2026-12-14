import Langlands.Global.GeneralLinearResidualTwoBlockSpectrum
import Langlands.Analysis.CompactHeightLaplace

/-! # Realizing two-block scalar differences by height translations -/

noncomputable section

set_option autoImplicit false
open MeasureTheory Langlands.Analysis Langlands.Unramified

namespace Langlands.Global.GeneralLinearResidual

variable (r t : ℕ) (a : ∀ i, Fin (1 * twoBlockRanks r t i) → ℂˣ) (q : ℝ)
    {p : ℕ} [Fact p.Prime] (K : PadicField p)

local notation "B" => (Σ i, Fin (1 * twoBlockRanks r t i))
local notation "J" => Fin ((r + t + 1) + 2)
local notation "V" => EuclideanSpace ℝ (Fin 1)

/-- The selected entries contribute their centred logarithmic shifts. -/
def twoBlockSubsetHeight (s : Finset B) : V :=
  WithLp.toLp 2 fun _ => ∑ j ∈ s, Real.log q * twoBlockDirection r t j.1

/-- The constant part of a term in the elementary symmetric polynomial,
including the spherical normalization. -/
def twoBlockSubsetWeight (i : J) (s : Finset B) : ℂ :=
  (Real.sqrt (K.canonicalTopologicalData.residueCardinality : ℝ) : ℂ) ^
    (i.val * ((r + t + 1) + 1 - i.val)) * ∏ j ∈ s, (a j.1 j.2 : ℂ)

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

theorem standardHeckeScalar_twoBlockLineEigenvalues (i : J) (z : ℂ) :
    standardHeckeScalar K (twoBlockLineEigenvalues r t a q z) i =
      ∑ s ∈ Finset.univ.powerset.filter (fun s : Finset B => s.card = i.val),
        twoBlockSubsetWeight r t a K i s * Complex.exp (-(z * (twoBlockSubsetHeight r t q s 0 : ℂ))) := by
  let b (j : B) : ℂˣ := a j.1 j.2 * Units.mk0
    (Complex.exp (-(Real.log q : ℂ) * (z * twoBlockDirection r t j.1))) (Complex.exp_ne_zero _)
  have he : (twoBlockLineEigenvalues r t a q z : Multiset ℂˣ) = Finset.univ.val.map b := rfl
  rw [standardHeckeScalar, elementary_of_map b _ he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [b, Units.val_mul, Units.val_mk0, Finset.prod_mul_distrib, ← Complex.exp_sum,
    twoBlockSubsetWeight, mul_assoc]
  congr 2
  change _ = Complex.exp (-(z * ((∑ j ∈ s, Real.log q * twoBlockDirection r t j.1 : ℝ) : ℂ)))
  rw [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

variable (A : Eigenvalues ((r + t + 1) + 1))

/-- Finite translations on the source height profile for a standard Hecke
operator minus its scalar at `A`. -/
def twoBlockHeckeProfile (i : J) (f : V → ℂ) (x : V) : ℂ :=
  (∑ s ∈ Finset.univ.powerset.filter (fun s : Finset B => s.card = i.val),
    twoBlockSubsetWeight r t a K i s * f (x - twoBlockSubsetHeight r t q s)) -
      standardHeckeScalar K A i * f x

theorem contDiff_twoBlockHeckeProfile (i : J) {f : V → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (twoBlockHeckeProfile r t a q K A i f) := by
  unfold twoBlockHeckeProfile
  refine (ContDiff.sum fun s _ => contDiff_const.mul ?_).sub (contDiff_const.mul hf)
  exact hf.comp (contDiff_id.sub contDiff_const)

private theorem compact_translate {f : V → ℂ} (hs : HasCompactSupport f) (y : V) (w : ℂ) :
    HasCompactSupport (fun x => w * f (x - y)) := by
  simp only [sub_eq_add_neg]
  exact (hs.comp_homeomorph (Homeomorph.addRight (-y))).mul_left (f := fun _ => w)

theorem hasCompactSupport_twoBlockHeckeProfile (i : J) {f : V → ℂ} (hs : HasCompactSupport f) :
    HasCompactSupport (twoBlockHeckeProfile r t a q K A i f) := by
  let u (s : Finset B) (x : V) := twoBlockSubsetWeight r t a K i s * f (x - twoBlockSubsetHeight r t q s)
  have h := HasCompactSupport.finset_sum (s := Finset.univ.powerset.filter
    (fun s : Finset B => s.card = i.val)) (f := u) fun s _ => compact_translate hs _ _
  unfold twoBlockHeckeProfile
  simpa only [u, Finset.sum_apply, Pi.sub_def, Pi.mul_def] using
    h.sub (hs.mul_left (f := fun _ => standardHeckeScalar K A i))

private def kernel (z : ℂ) (x : V) := Complex.exp (-(z * (x 0 : ℂ)))

private theorem integrable_translate {f : V → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)
    (z w : ℂ) (y : V) : Integrable fun x => kernel z x * (w * f (x - y)) := by
  have hk : Continuous (kernel z) := by
    unfold kernel
    fun_prop
  exact (hk.mul (continuous_const.mul (hf.comp (continuous_id.sub continuous_const)))).integrable_of_hasCompactSupport
    (compact_translate hs y w).mul_left

private theorem integral_translate (f : V → ℂ) (z w : ℂ) (y : V) :
    (∫ x, kernel z x * (w * f (x - y))) =
      w * Complex.exp (-(z * (y 0 : ℂ))) * ∫ x, kernel z x * f x := by
  rw [← integral_sub_right_eq_self (fun x => kernel z x * f x) y, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have he : kernel z x = Complex.exp (-(z * (y 0 : ℂ))) * kernel z (x - y) := by
    rw [kernel, kernel, ← Complex.exp_add, PiLp.sub_apply, Complex.ofReal_sub]
    congr 1
    ring
  dsimp only
  rw [he]
  ring

private theorem laplace_one (f : V → ℂ) (z : ℂ) :
    compactHeightLaplace f (fun _ => z) = ∫ x, kernel z x * f x := by
  change (∫ x : V, Complex.exp (-∑ j, z * (x j : ℂ)) * f x) = _
  simp [kernel]

/-- In the negative-phase Laplace convention the translated profile has
exactly the multiplier of the two-block Hecke difference, for every `z`. -/
theorem compactHeightLaplace_twoBlockHeckeProfile (i : J) {f : V → ℂ}
    (hf : Continuous f) (hs : HasCompactSupport f) (z : ℂ) :
    compactHeightLaplace (twoBlockHeckeProfile r t a q K A i f) (fun _ => z) =
      twoBlockHeckeDifference r t a q K A i z * compactHeightLaplace f (fun _ => z) := by
  let U := Finset.univ.powerset.filter (fun s : Finset B => s.card = i.val)
  let w := twoBlockSubsetWeight r t a K i
  let y := twoBlockSubsetHeight r t q
  let b := standardHeckeScalar K A i
  have h₁ (s : Finset B) := integrable_translate hf hs z (w s) (y s)
  have h₂ : Integrable (fun x => kernel z x * (b * f x)) :=
    by simpa using integrable_translate hf hs z b 0
  have h₃ : (∫ x, kernel z x * (b * f x)) = b * ∫ x, kernel z x * f x :=
    by simpa using integral_translate f z b 0
  rw [laplace_one, laplace_one, twoBlockHeckeDifference,
    standardHeckeScalar_twoBlockLineEigenvalues, sub_mul, Finset.sum_mul]
  unfold twoBlockHeckeProfile
  simp only [mul_sub, Finset.mul_sum]
  rw [integral_sub (integrable_finsetSum U (fun s _ => h₁ s)) h₂,
    integral_finsetSum U (fun s _ => h₁ s), h₃]
  exact congrArg (· - b * ∫ x, kernel z x * f x)
    (Finset.sum_congr rfl fun s _ => integral_translate f z (w s) (y s))

end Langlands.Global.GeneralLinearResidual
