import Langlands.Representation.RealReductive.UnitaryCartan.Vandermonde
import Langlands.Shimura.Unitary.HarrisUnitaryCayleyChart

/-! # The unitary Vandermonde in inverse Cayley coordinates -/

open Filter Function Langlands.Shimura Matrix Set Topology
open scoped ContDiff

namespace Langlands.RealReductive

noncomputable section

/-- The imaginary coordinate of the inverse Cayley image of a circle point. -/
def unitaryCayleyAngle (t : ℝ) : ℝ :=
  (cayleyInverse (circlePoint t)).im

@[simp] theorem unitaryCayleyAngle_zero : unitaryCayleyAngle 0 = 0 := by
  have hC : cayleyTransform (0 : ℂ) = 1 := by simp [cayleyTransform]
  rw [unitaryCayleyAngle, circlePoint_zero, ← hC, cayleyInverse_cayleyTransform (by simp),
    Complex.zero_im]

theorem cayleyInverse_circlePoint_eq {t : ℝ} (ht : circlePoint t + 1 ≠ 0) :
    cayleyInverse (circlePoint t) = (unitaryCayleyAngle t : ℂ) * Complex.I := by
  let σ := AlgebraInvolution.ofStar (R := ℝ) (A := ℂ)
  have hu : circlePoint t * star (circlePoint t) = 1 := by
    rw [star_circlePoint, ← circlePoint_add, add_neg_cancel, circlePoint_zero]
  have hv : star (circlePoint t) * circlePoint t = 1 := by rw [mul_comm, hu]
  have hs : star (cayleyInverse (circlePoint t)) = -cayleyInverse (circlePoint t) :=
    involution_cayleyInverse σ hu hv (isUnit_iff_ne_zero.mpr ht)
  have hre : (cayleyInverse (circlePoint t)).re = 0 := by
    have he := congrArg Complex.re hs
    rw [Complex.star_def, Complex.conj_re, Complex.neg_re] at he
    linarith
  apply Complex.ext <;> simp [unitaryCayleyAngle, hre]

theorem hasDerivAt_unitaryCayleyAngle_zero : HasDerivAt unitaryCayleyAngle (1 / 2) 0 := by
  have h := hasDerivAt_cayleyInverse_mul_exp (Y := (0 : ℂ)) (by simp) Complex.I
  have hC : cayleyTransform (0 : ℂ) = 1 := by simp [cayleyTransform]
  have hD : HasDerivAt (fun t : ℝ => cayleyInverse (circlePoint t))
      ((1 / 2 : ℝ) • Complex.I) 0 := by
    simpa only [hC, one_mul, add_zero, sub_zero, mul_one, circlePoint, Complex.real_smul,
      ← Complex.exp_eq_exp_ℂ] using h
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hD
  change HasDerivAt (fun t => (cayleyInverse (circlePoint t)).im) (1 / 2) 0
  simpa [Function.comp_def, Complex.imCLM_apply] using hi

theorem contDiffAt_unitaryCayleyAngle {t : ℝ} (ht : circlePoint t + 1 ≠ 0) :
    ContDiffAt ℝ ∞ unitaryCayleyAngle t :=
  Complex.imCLM.contDiff.contDiffAt.comp t
    ((analyticAt_cayleyInverse (isUnit_iff_ne_zero.mpr ht)).contDiffAt.comp t
      contDiff_circlePoint.contDiffAt)

variable {ι : Type*} [Fintype ι] {n : ℕ}

local notation "Angles" => TorusAngles ι n
local notation "A" => ProductMatrices ι n
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

omit [Fintype ι] in
/-- The diagonal inverse Cayley matrix has entries given by the scalar
inverse Cayley coordinates. -/
theorem cayleyInverse_angleMatrices {θ : Angles} (h : IsUnit (angleMatrices ι n θ + 1)) :
    cayleyInverse (angleMatrices ι n θ) =
      fun i => Matrix.diagonal fun k => (unitaryCayleyAngle (θ (i, k)) : ℂ) * Complex.I := by
  funext i
  let v (k : Fin n) := circlePoint (θ (i, k)) + 1
  let e := Pi.evalRingHom (fun _ : ι => Mat) i
  let d := Matrix.diagonalRingHom (Fin n) ℂ
  have he : (angleMatrices ι n θ + 1) i = d v := by
    change (Matrix.diagonal fun k => circlePoint (θ (i, k))) + 1 = Matrix.diagonal v
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_add]
  have heU : IsUnit ((angleMatrices ι n θ + 1) i) := h.map e
  rw [he] at heU
  have hv : IsUnit v := Matrix.isUnit_diagonal.mp heU
  have hi : (Ring.inverse (angleMatrices ι n θ + 1)) i = d (Ring.inverse v) := by
    rw [show (Ring.inverse (angleMatrices ι n θ + 1)) i =
      Ring.inverse ((angleMatrices ι n θ + 1) i) from h.map_ringInverse e,
      he, ← hv.map_ringInverse d]
  change (1 : Mat) - (2 : ℝ) • (Ring.inverse (angleMatrices ι n θ + 1)) i = _
  rw [hi]
  change (1 : Mat) - (2 : ℝ) • Matrix.diagonal (Ring.inverse v) = _
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
  congr 1
  funext k
  let e' := Pi.evalRingHom (fun _ : Fin n => ℂ) k
  have hne : circlePoint (θ (i, k)) + 1 ≠ 0 := isUnit_iff_ne_zero.mp (hv.map e')
  change (1 : ℂ) - (2 : ℝ) • Ring.inverse v k = _
  rw [← cayleyInverse_circlePoint_eq hne, cayleyInverse, Ring.inverse_eq_inv]
  have heq := hv.map_ringInverse e'
  change Ring.inverse v k = Ring.inverse (v k) at heq
  rw [heq, Ring.inverse_eq_inv]

/-- The linear Vandermonde evaluated on the imaginary diagonal with the given
real coordinates. -/
def unitaryLieVandermonde (x : Angles) : ℂ :=
  ∏ i : ι, ∏ k : Fin n, ∏ l : Fin n,
    if k < l then ((x (i, k) - x (i, l) : ℝ) : ℂ) * Complex.I else 1

private theorem prod_root_coordinate_factors {M : Type*} [CommMonoid M] (f : Fin n → M) :
    (∏ k : Fin n, ∏ l : Fin n, if k < l then f k * f l else 1) =
      ∏ k : Fin n, f k ^ (n - 1) := by
  let a (k l : Fin n) := if k < l then f k else 1
  let b (k l : Fin n) := if l < k then f k else 1
  have he (k l : Fin n) : (if k < l then f k * f l else 1) = a k l * b l k := by
    by_cases h : k < l <;> simp [a, b, h]
  simp_rw [he, Finset.prod_mul_distrib]
  rw [show (∏ k : Fin n, ∏ l : Fin n, b l k) = ∏ k : Fin n, ∏ l : Fin n, b k l from
    Finset.prod_comm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Finset.prod_mul_distrib]
  have hab (l : Fin n) : a k l * b k l = if l ≠ k then f k else 1 := by
    rcases lt_trichotomy k l with h | rfl | h
    · simp [a, b, h, h.ne', not_lt_of_gt h]
    · simp [a, b]
    · simp [a, b, h, h.ne, not_lt_of_gt h]
  simp_rw [hab]
  rw [← Finset.prod_filter]
  have heq : Finset.univ.filter (fun l : Fin n => l ≠ k) = Finset.univ.erase k := by
    ext l
    simp
  rw [heq, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

/-- The ratio of the group Vandermonde to the linear Vandermonde in inverse
Cayley coordinates, continued through the collision hyperplanes. -/
def unitaryCayleyVandermondeFactor (θ : Angles) : ℂ :=
  (∏ _i : ι, ∏ k : Fin n, ∏ l : Fin n, if k < l then (1 : ℂ) / 2 else 1) *
    ∏ i : ι, ∏ k : Fin n, (circlePoint (θ (i, k)) + 1) ^ (n - 1)

private theorem unitaryCayleyVandermondeFactor_eq_prod (θ : Angles) :
    unitaryCayleyVandermondeFactor θ =
      ∏ i : ι, ∏ k : Fin n, ∏ l : Fin n,
        if k < l then (circlePoint (θ (i, k)) + 1) * (circlePoint (θ (i, l)) + 1) / 2 else 1 := by
  symm
  have he (i : ι) (k l : Fin n) :
      (if k < l then (circlePoint (θ (i, k)) + 1) * (circlePoint (θ (i, l)) + 1) / 2 else 1) =
        (if k < l then (1 : ℂ) / 2 else 1) *
          (if k < l then (circlePoint (θ (i, k)) + 1) * (circlePoint (θ (i, l)) + 1) else 1) := by
    by_cases h : k < l <;> simp [h, div_eq_mul_inv, mul_comm]
  simp_rw [he, Finset.prod_mul_distrib, prod_root_coordinate_factors]
  rfl

theorem contDiff_unitaryCayleyVandermondeFactor :
    ContDiff ℝ ∞ (unitaryCayleyVandermondeFactor (ι := ι) (n := n)) :=
  contDiff_const.mul (contDiff_prod fun i _ => contDiff_prod fun k _ =>
    ((contDiff_circlePoint.comp (contDiff_apply ℝ _ (i, k))).add contDiff_const).pow _)

theorem unitaryCayleyVandermondeFactor_ne_zero {θ : Angles}
    (hθ : ∀ i k, circlePoint (θ (i, k)) + 1 ≠ 0) : unitaryCayleyVandermondeFactor θ ≠ 0 := by
  rw [unitaryCayleyVandermondeFactor_eq_prod]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun k _ =>
    Finset.prod_ne_zero_iff.mpr fun l _ => ?_
  by_cases h : k < l <;> simp [h, hθ i k, hθ i l]

/-- The smooth factor is invariant under relabeling the coordinates in each
unitary factor. -/
theorem unitaryCayleyVandermondeFactor_permute (θ : Angles) (w : ι → Equiv.Perm (Fin n)) :
    unitaryCayleyVandermondeFactor (fun r => θ (r.1, w r.1 r.2)) =
      unitaryCayleyVandermondeFactor θ := by
  unfold unitaryCayleyVandermondeFactor
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  exact Equiv.prod_comp (w i) (fun k => (circlePoint (θ (i, k)) + 1) ^ (n - 1))

/-- The group Vandermonde is the linear Vandermonde in inverse Cayley
coordinates times the smooth factor. -/
theorem vandermonde_eq_unitaryCayleyVandermonde (θ : Angles)
    (hθ : ∀ i k, circlePoint (θ (i, k)) + 1 ≠ 0) :
    vandermonde ι n θ = unitaryCayleyVandermondeFactor θ *
      unitaryLieVandermonde (unitaryCayleyAngle ∘ θ) := by
  rw [unitaryCayleyVandermondeFactor_eq_prod]
  unfold vandermonde unitaryLieVandermonde
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases hkl : k < l
  · simp only [hkl, ite_true, Function.comp_apply, Complex.ofReal_sub, sub_mul,
      ← cayleyInverse_circlePoint_eq (hθ _ _)]
    simp only [cayleyInverse, Complex.real_smul, Complex.ofReal_ofNat, Ring.inverse_eq_inv]
    field_simp [hθ i k, hθ i l]
    ring
  · simp [hkl]

/-- Near zero, Cayley coordinates identify the regular loci of the group and
linear Vandermondes. -/
theorem eventually_unitaryCayleyVandermonde_ne_zero_iff :
    ∀ᶠ θ : Angles in 𝓝 0, vandermonde ι n θ ≠ 0 ↔
      unitaryLieVandermonde (unitaryCayleyAngle ∘ θ) ≠ 0 := by
  have h : ∀ᶠ θ : Angles in 𝓝 0, ∀ i k, circlePoint (θ (i, k)) + 1 ≠ 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    have hcont : Continuous (fun θ : Angles => circlePoint (θ (i, k)) + 1) :=
      (contDiff_circlePoint.continuous.comp (continuous_apply _)).add continuous_const
    exact (isOpen_ne.preimage hcont).mem_nhds (by
      change circlePoint 0 + 1 ≠ 0
      rw [circlePoint_zero]
      norm_num)
  filter_upwards [h] with θ hθ
  rw [vandermonde_eq_unitaryCayleyVandermonde θ hθ, mul_ne_zero_iff]
  exact and_iff_right (unitaryCayleyVandermondeFactor_ne_zero hθ)

end

end Langlands.RealReductive
