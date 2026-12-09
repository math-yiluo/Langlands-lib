import Langlands.Representation.RealReductive.UnitaryLieOrbitalCommDeriv

/-!
# Cartan and commutator directions on the unitary Lie algebra

At a regular imaginary diagonal, a skew direction decomposes into its
imaginary diagonal and a commutator. The commutator preimage divides
each off-diagonal entry by the corresponding difference of diagonal
entries.
-/

open Function Langlands.Shimura Matrix MeasureTheory MeasureTheory.Measure
open scoped BigOperators Classical ContDiff Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n

/-- The imaginary parts of the diagonal entries of an ambient matrix. -/
def unitaryCartanAngles (X : A) : Angles :=
  fun ik => (X ik.1 ik.2 ik.2).im

/-- Off-diagonal division by the differences of the imaginary eigenvalues.
This is the commutator preimage of the off-diagonal part at a regular
diagonal point. -/
def unitaryCartanCommutatorPreimage (θ : Angles) (X : A) : A :=
  fun i a b => if a = b then 0 else
    X i a b / (((θ (i, a) - θ (i, b) : ℝ) : ℂ) * Complex.I)

omit [Fintype ι] in
private theorem star_diagonal_of_skew {X : A} (hX : productUnitaryInvolution ι n p X = -X)
    (i : ι) (a : Fin n) : star (X i a a) = -X i a a := by
  have h := congrArg (fun Y : A => Y i a a) hX
  change signatureAdjoint n (p i) (X i) a a = -X i a a at h
  rw [ComplexMatrix.signatureAdjoint_entry] at h
  by_cases ha : a.val < p i <;> simpa [ha] using h

omit [Fintype ι] in
private theorem diagonal_eq_imaginary_of_skew {X : A}
    (hX : productUnitaryInvolution ι n p X = -X) (i : ι) (a : Fin n) :
    X i a a = ((X i a a).im : ℂ) * Complex.I := by
  have hre := congrArg Complex.re (star_diagonal_of_skew hX i a)
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero]
    linarith
  · simp [Complex.mul_im]

omit [Fintype ι] in
theorem unitaryCartanCommutatorPreimage_skew (θ : Angles) {X : A}
    (hX : productUnitaryInvolution ι n p X = -X) :
    productUnitaryInvolution ι n p (unitaryCartanCommutatorPreimage θ X) =
      -unitaryCartanCommutatorPreimage θ X := by
  ext i a b
  change signatureAdjoint n (p i) (unitaryCartanCommutatorPreimage θ X i) a b =
    -unitaryCartanCommutatorPreimage θ X i a b
  rw [ComplexMatrix.signatureAdjoint_entry]
  by_cases hab : a = b
  · subst b
    simp [unitaryCartanCommutatorPreimage]
  have h := congrArg (fun Y : A => Y i a b) hX
  change signatureAdjoint n (p i) (X i) a b = -X i a b at h
  rw [ComplexMatrix.signatureAdjoint_entry] at h
  have hconj :
      star (((θ (i, b) - θ (i, a) : ℝ) : ℂ) * Complex.I) =
        ((θ (i, a) - θ (i, b) : ℝ) : ℂ) * Complex.I := by
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  simp only [unitaryCartanCommutatorPreimage, hab, Ne.symm hab, ite_false, star_div₀, hconj]
  rw [← mul_div_assoc, div_mul_eq_mul_div, h, neg_div]

/-- A signature-skew direction at a regular imaginary diagonal is the
sum of its diagonal and the indicated infinitesimal conjugation. -/
theorem torusAngleMap_add_unitaryLieCommutator (θ : Angles) (hθ : ∀ i, Injective fun k => θ (i, k))
    {X : A} (hX : productUnitaryInvolution ι n p X = -X) :
    torusAngleMap ι n (unitaryCartanAngles X) +
      unitaryLieCommutator (unitaryCartanCommutatorPreimage θ X) (torusAngleMap ι n θ) = X := by
  ext i a b
  change torusAngleMap ι n (unitaryCartanAngles X) i a b +
    ((torusAngleMap ι n θ i * unitaryCartanCommutatorPreimage θ X i) a b -
    (unitaryCartanCommutatorPreimage θ X i * torusAngleMap ι n θ i) a b) = X i a b
  simp only [torusAngleMap_apply, diagonal_mul, mul_diagonal, unitaryCartanAngles,
    unitaryCartanCommutatorPreimage]
  by_cases hab : a = b
  · subst b
    simpa using (diagonal_eq_imaginary_of_skew hX i a).symm
  have hgap : (((θ (i, a) - θ (i, b) : ℝ) : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (fun he => hab (hθ i he))))
      Complex.I_ne_zero
  simp only [diagonal_apply_ne _ hab, hab, ite_false, zero_add]
  calc
    _ = (((θ (i, a) - θ (i, b) : ℝ) : ℂ) * Complex.I) *
        (X i a b / (((θ (i, a) - θ (i, b) : ℝ) : ℂ) * Complex.I)) := by
      push_cast
      ring
    _ = _ := mul_div_cancel₀ _ hgap

/-- A skew orbital derivative in one arbitrary matrix direction can be
written with a Cartan direction plus the lower commutator derivatives. -/
theorem iteratedFDeriv_unitaryLieMatrixOrbitGroupIntegral_snoc_cartan
    (μ : Measure G) [IsHaarMeasure μ] {F : A → ℂ}
    (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F)
    (θ : Angles) (hθ : ∀ i, Injective fun k => θ (i, k))
    {X : A} (hX : productUnitaryInvolution ι n p X = -X) {k : ℕ} (w : Fin k → A) :
    let D := torusAngleMap ι n θ
    let f := unitaryLieMatrixOrbitGroupIntegral μ F
    let B := unitaryCartanCommutatorPreimage θ X
    iteratedFDeriv ℝ (k + 1) f D (Fin.snoc w X) =
      iteratedFDeriv ℝ (k + 1) f D (Fin.snoc w (torusAngleMap ι n (unitaryCartanAngles X))) -
      ∑ i : Fin k, iteratedFDeriv ℝ k f D (update w i (unitaryLieCommutator B (w i))) := by
  let D := torusAngleMap ι n θ
  let f := unitaryLieMatrixOrbitGroupIntegral μ F
  let B := unitaryCartanCommutatorPreimage θ X
  let X₀ := torusAngleMap ι n (unitaryCartanAngles X)
  let d (i : ι) (a : Fin n) : ℂ := (θ (i, a) : ℂ) * Complex.I
  have hd (i : ι) : Injective (d i) := by
    intro a b he
    exact hθ i (Complex.ofReal_injective
      (mul_right_cancel₀ Complex.I_ne_zero he : (θ (i, a) : ℂ) = (θ (i, b) : ℂ)))
  have hrec : iteratedFDeriv ℝ (k + 1) f D (Fin.snoc w (unitaryLieCommutator B D)) =
      - ∑ i : Fin k, iteratedFDeriv ℝ k f D (update w i (unitaryLieCommutator B (w i))) :=
    iteratedFDeriv_unitaryLieMatrixOrbitGroupIntegral_snoc_commutator μ hF hS d hd
      (unitaryCartanCommutatorPreimage_skew θ hX) w
  let C := (iteratedFDeriv ℝ (k + 1) f D).curryRight w
  have hC : ∀ Y : A, C Y = iteratedFDeriv ℝ (k + 1) f D (Fin.snoc w Y) := fun _ => rfl
  calc
    _ = C (X₀ + unitaryLieCommutator B D) := by
      rw [torusAngleMap_add_unitaryLieCommutator θ hθ hX]
      rfl
    _ = C X₀ + C (unitaryLieCommutator B D) := map_add C _ _
    _ = _ := by rw [hC, hC, hrec, sub_eq_add_neg]

end

end Langlands.RealReductive
