import Langlands.Stabilization.Local.Archimedean.RealEpsilonCenter
import Langlands.Stabilization.Local.Archimedean.SingularDerivativeBoundProof

/-! # Cancellation in the two systems and the action of the centre -/

noncomputable section

set_option autoImplicit false

open Classical Finset Set Langlands.Endoscopy.SimultaneousTransfer
open scoped ContDiff
namespace Langlands.Stabilization.Local.Archimedean
open SingularDerivativeBoundProof RealKData

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => MvPolynomial (Fin n) ℂ

private lemma eval_const (φ : E → ℂ) (x : E) (c : ℂ) :
    evalOp φ x (MvPolynomial.C c) = c * φ x := by
  have h : euclideanMonomialOperator 0 φ = φ := by
    simp [euclideanMonomialOperator, List.foldr_fixed]
  rw [← mul_one (MvPolynomial.C c), ← MvPolynomial.smul_eq_C_mul, map_smul]
  simp [evalOp_apply, constantCoefficientOperator, h]

private lemma eval_var {s : Set E} (hs : IsOpen s) {φ : E → ℂ} (h : ContDiffOn ℝ ∞ φ s)
    {x : E} (hx : x ∈ s) (U : P) (i : Fin n) :
    evalOp φ x (U * MvPolynomial.X i) =
      fderiv ℝ (constantCoefficientOperator U φ) x (EuclideanSpace.single i 1) := by
  rw [fderiv_constantCoefficientOperator hs h hx, dirPoly_apply]
  simp [EuclideanSpace.single, PiLp.single_apply, ite_smul]

/-- Differentiate a difference known only on the open set. -/
lemma operator_sub_on {s : Set E} (hs : IsOpen s) {φ ψ g : E → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ s) (hψ : ContDiffOn ℝ ∞ ψ s) (hg : EqOn g (φ - ψ) s) (U : P) :
    EqOn (constantCoefficientOperator U g)
      (constantCoefficientOperator U φ - constantCoefficientOperator U ψ) s := by
  induction U using MvPolynomial.induction_on with
  | C c =>
    intro x hx
    simp only [Pi.sub_apply, ← evalOp_apply, eval_const, hg hx, mul_sub]
  | add U V hU hV =>
    intro x hx
    simp only [Pi.sub_apply, ← evalOp_apply, map_add]
    simp only [evalOp_apply, hU hx, hV hx, Pi.sub_apply]
    abel
  | mul_X U i ih =>
    intro x hx
    have hd {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f s) :
        DifferentiableAt ℝ (constantCoefficientOperator U f) x :=
      ((contDiffOn_constantCoefficientOperator hs hf U).contDiffAt
        (hs.mem_nhds hx)).differentiableAt (by simp)
    have hk := (hφ.sub hψ).congr hg
    rw [Pi.sub_apply, ← evalOp_apply, ← evalOp_apply, ← evalOp_apply,
      eval_var hs hk hx, eval_var hs hφ hx, eval_var hs hψ hx,
      (ih.eventuallyEq_of_mem (hs.mem_nhds hx)).fderiv_eq, fderiv_sub (hd hφ) (hd hψ)]
    rfl

/-- MW IX.8.2 (6) on the regular charts and IX.8.3 (1) for the global map. -/
theorem realEpsilonCenter : RealEpsilonCenterStatement := by
  intro A C W _ _ D Z act
  -- The right side of (6) can be computed with any representative on the chart.
  have scalar (p : D.K) (T : D.Torus Z p) (eq : T.Equations act) (z : Z) (f : C.Q)
      {g : T.Space → ℂ} (hg : EqOn g (T.difference f) T.domain) :
      EqOn (T.difference (act z f)) (constantCoefficientOperator (T.hc z) g) T.domain := by
    obtain ⟨hI, hJ, I, J, op, locality, ind, ord, endo⟩ := eq
    intro X hX
    have sum : (∑ i, op i z (J i f) X) = ∑ i, op i z (I i f) X :=
      sum_congr rfl fun i _ => locality i z _ _ (ind i f) hX
    rw [Torus.difference, Pi.sub_apply, endo z f X hX, ord z f X hX, sum,
      add_sub_add_right_eq_sub]
    exact (operator_sub_on (Metric.isOpen_ball.inter T.isOpen) (hJ f) (hI f) hg (T.hc z) hX).symm
  constructor
  · intro p T eq z f
    exact scalar p T eq z f (fun _ _ => rfl)
  intro S actM cover link h z f
  apply S.separates
  intro p δ hδ
  obtain ⟨T, eq, rad, X, hX, rfl⟩ := cover p δ hδ
  -- The transfer presentation is available throughout the open chart.
  have rep (g : C.Q) : EqOn (T.value (D.epsilon h g)) (T.difference g) T.domain := by
    intro Y hY
    have corr : D.Correction g (D.correction h g) := (h g).choose_spec
    rw [Torus.value, RealKData.epsilon, map_sub, corr.2 p _ (T.regular Y hY) _ (T.transfer Y hY),
      link p _ (T.regular Y hY) _ (T.transfer Y hY), add_sub_cancel_left,
      RealKData.defect, LinearMap.sub_apply, LinearMap.sum_apply]
    rfl
  calc
    T.value (D.epsilon h (act z f)) X = T.difference (act z f) X := rep (act z f) hX
    _ = constantCoefficientOperator (T.hc z) (T.value (D.epsilon h f)) X :=
      scalar p T eq z f (rep f) hX
    _ = T.value (actM z (D.epsilon h f)) X := (rad z _ hX).symm

end Langlands.Stabilization.Local.Archimedean
