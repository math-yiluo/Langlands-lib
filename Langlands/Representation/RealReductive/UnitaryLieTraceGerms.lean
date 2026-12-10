import Langlands.Analysis.QuadraticGermCommutator
import Langlands.Representation.RealReductive.UnitaryLieChamberCutoffConjugation
import Langlands.Representation.RealReductive.UnitaryLieTraceContraction

/-!
# Negative-trace differentiation on ambient smooth germs

The trace Laplacian is a constant quadratic germ operator. Its gradient
contraction inverts the negative trace form on signature-skew matrices.
-/

open Filter Function Langlands.Analysis Langlands.Shimura Matrix Set
open scoped BigOperators Classical ComplexOrder ContDiff Matrix.Norms.Operator Topology

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Dual" => A →L[ℝ] ℝ
local notation "Directions" => (ι × Fin n) ⊕ (ι × Fin n × Fin n × Bool)

open SmoothComplexGerm (ofFun)
open private traceDirection traceWeight trace_reconstruction unitaryLieTraceContraction_apply from
  Langlands.Representation.RealReductive.UnitaryLieTraceContraction

/-- Quadratic germ differentiation using the inverse negative trace form. -/
def unitaryLieTraceLaplacianGerm (p : ι → ℕ) (Y : A) :
    Module.End ℂ (SmoothComplexGerm Y) :=
  SmoothComplexGerm.quadraticOperator Y (traceDirection p) (traceWeight p)

/-- The contracted derivative direction of a real ambient covector. -/
def unitaryLieTraceGradient (p : ι → ℕ) (q : Dual) : A :=
  SmoothComplexGerm.quadraticGradient (traceDirection p) (traceWeight p) q

omit [Fintype ι] in
theorem productUnitaryInvolution_eq_neg_of_mem_positiveCone {X : A}
    (hX : X ∈ unitaryLiePositiveCone p) : productUnitaryInvolution ι n p X = -X := by
  funext i
  let J := signatureMatrix n (p i)
  have hH : ((-Complex.I) • (J * X i))ᴴ = (-Complex.I) • (J * X i) :=
    (hX i).isHermitian
  have hJ : Jᴴ = J := signatureMatrix_star n (p i)
  rw [conjTranspose_smul, conjTranspose_mul, hJ, show star (-Complex.I) = Complex.I by simp] at hH
  have hskew : (X i)ᴴ * J = -(J * X i) := by
    apply (smul_right_injective (M := Matrix (Fin n) (Fin n) ℂ) Complex.I_ne_zero)
    change Complex.I • ((X i)ᴴ * J) = Complex.I • -(J * X i)
    rw [smul_neg, ← neg_smul]
    exact hH
  change signatureAdjoint n (p i) (X i) = -X i
  rw [signatureAdjoint_eq, mul_assoc]
  change J * ((X i)ᴴ * J) = _
  rw [hskew, mul_neg, ← mul_assoc, signatureMatrix_sq, one_mul]

/-- Pairing the contracted direction with a signature-skew matrix recovers
the original ambient covector on that matrix. -/
theorem unitaryLieNegativeTraceCovector_traceGradient (q : Dual) {X : A}
    (hX : productUnitaryInvolution ι n p X = -X) :
    unitaryLieNegativeTraceCovector (unitaryLieTraceGradient p q) X = q X := by
  have hsymm (Z : A) : productTraceForm ι n Z X = productTraceForm ι n X Z := by
    simp only [productTraceForm_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.trace_mul_comm]
  rw [unitaryLieNegativeTraceCovector_apply, hsymm]
  let L : A →ₗ[ℝ] ℝ := -(productTraceForm ι n X)
  change L (∑ j : Directions, (traceWeight p j * q (traceDirection p j)) • traceDirection p j) = q X
  rw [← congrArg q (trace_reconstruction hX)]
  simp only [_root_.map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => by
    change (traceWeight p j * q (traceDirection p j)) * L (traceDirection p j) =
      (traceWeight p j * L (traceDirection p j)) * q (traceDirection p j)
    rw [mul_right_comm]

theorem contDiffAt_unitaryLieTraceLaplacian {f : A → ℂ} {Y : A}
    (hf : ContDiffAt ℝ ∞ f Y) : ContDiffAt ℝ ∞ (unitaryLieTraceLaplacian p f) Y := by
  rw [show unitaryLieTraceLaplacian p f =
      (unitaryLieTraceContraction p) ∘ iteratedFDeriv ℝ 2 f from
    funext (unitaryLieTraceLaplacian_eq_traceContraction f)]
  have hd : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ 2 f) Y := hf.iteratedFDeriv_right (by simp)
  exact (unitaryLieTraceContraction p).contDiff.contDiffAt.comp Y hd

set_option backward.isDefEq.respectTransparency false in
theorem unitaryLieTraceLaplacian_conj {f : A → ℂ}
    (hf : ∀ (g : G) Y, f (unitaryLieMatrixConjugation g Y) = f Y) (g : G) (Y : A) :
    unitaryLieTraceLaplacian p f (unitaryLieMatrixConjugation g Y) =
      unitaryLieTraceLaplacian p f Y := by
  let L := unitaryLieMatrixConjugationEquiv g
  have hcomp : f ∘ L = f := funext (hf g)
  have h : iteratedFDeriv ℝ 2 (f ∘ L) Y =
      (iteratedFDeriv ℝ 2 f (L Y)).compContinuousLinearMap fun _ => L.toContinuousLinearMap := by
    simpa only [preimage_univ, iteratedFDerivWithin_univ] using
      L.iteratedFDerivWithin_comp_right (s := univ) f uniqueDiffOn_univ
        (x := Y) (mem_univ _) 2
  rw [hcomp] at h
  calc
    _ = unitaryLieTraceContraction p (iteratedFDeriv ℝ 2 f (L Y)) :=
      unitaryLieTraceLaplacian_eq_traceContraction _ _
    _ = unitaryLieTraceContraction p ((iteratedFDeriv ℝ 2 f (L Y)).compContinuousLinearMap
        fun _ => L.toContinuousLinearMap) := (unitaryLieTraceContraction_conj _ g).symm
    _ = _ := (congrArg (unitaryLieTraceContraction p) h.symm).trans
      (unitaryLieTraceLaplacian_eq_traceContraction _ _).symm

private theorem ofFun_finset_sum {σ : Type*} {Y : A} {s : Finset σ} {f : σ → A → ℂ}
    (hf : ∀ j, ContDiffAt ℝ ∞ (f j) Y) :
    ofFun (ContDiffAt.sum (fun j _ => hf j) (s := s)) = ∑ j ∈ s, ofFun (hf j) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, ← ih, ← SmoothComplexGerm.ofFun_add]
    apply (SmoothComplexGerm.ofFun_eq_iff _ _).mpr
    exact Eventually.of_forall fun _ => Finset.sum_insert hj

theorem unitaryLieTraceLaplacianGerm_ofFun {f : A → ℂ} {Y : A}
    (hf : ContDiffAt ℝ ∞ f Y) :
    unitaryLieTraceLaplacianGerm p Y (ofFun hf) =
      ofFun (contDiffAt_unitaryLieTraceLaplacian (p := p) hf) := by
  let e : Directions → A := traceDirection p
  let c : Directions → ℝ := traceWeight p
  let D := SmoothComplexGerm.directionalOperator Y
  let f₂ (j : Directions) (Z : A) := fderiv ℝ (fun U => fderiv ℝ f U (e j)) Z (e j)
  have hs (j : Directions) : ContDiffAt ℝ ∞ (fun Z => (c j : ℂ) * f₂ j Z) Y :=
    contDiffAt_const.mul (SmoothComplexGerm.contDiffAt_directionalDerivative
      (SmoothComplexGerm.contDiffAt_directionalDerivative hf (e j)) (e j))
  have hterm (j : Directions) :
      (c j : ℂ) • (D (e j) ^ 2) (ofFun hf) = ofFun (hs j) := by
    rw [pow_two, Module.End.mul_apply]
    change (c j : ℂ) • (SmoothComplexGerm.directionalDerivative Y (e j))
      (SmoothComplexGerm.directionalDerivative Y (e j) (ofFun hf)) = _
    rw [SmoothComplexGerm.directionalDerivative_ofFun,
      SmoothComplexGerm.directionalDerivative_ofFun]
    rfl
  change (∑ j : Directions, (c j : ℂ) • D (e j) ^ 2) (ofFun hf) = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, hterm]
  rw [← ofFun_finset_sum hs]
  apply (SmoothComplexGerm.ofFun_eq_iff _ _).mpr
  have hd : ∀ᶠ Z in 𝓝 Y, ContDiffAt ℝ 2 f Z :=
    (hf.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp)
  filter_upwards [hd] with Z hZ
  change (∑ j : Directions, (c j : ℂ) * f₂ j Z) = unitaryLieTraceLaplacian p f Z
  refine (Finset.sum_congr rfl fun j _ => ?_).trans
    (unitaryLieTraceContraction_apply _).symm |>.trans
    (unitaryLieTraceLaplacian_eq_traceContraction _ _).symm
  have hD := hZ.differentiableAt_iteratedFDeriv (by norm_num : (1 : ℕ∞ω) < 2)
  have h := hD.iteratedFDeriv_succ_apply_left' (m := fun _ => e j)
  simp only [Fin.tail, iteratedFDeriv_one_apply] at h
  exact congrArg (fun z : ℂ => (c j : ℂ) * z) h.symm

end

end Langlands.RealReductive
