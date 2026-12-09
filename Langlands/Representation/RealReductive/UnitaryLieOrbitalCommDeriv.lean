import Langlands.Analysis.SmoothIteratedFDerivSymm
import Langlands.Geometry.Manifold.LinearLieGroup.Exponential
import Langlands.Representation.RealReductive.UnitaryLieMatrixOrbitalIntegral
import Langlands.Shimura.Unitary.SimilitudeArchimedean
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Commutator identities for the derivatives of a Lie orbital integral

The infinitesimal conjugation vector field is linear in the matrix
argument. Differentiating its vanishing on an invariant function
expresses a derivative with one commutator direction as a sum of
derivatives of one lower order.
-/

open Filter Function Langlands.LinearLieGroup Langlands.Shimura MeasureTheory
  MeasureTheory.Measure NormedSpace Topology
open scoped BigOperators Classical ContDiff Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

section LinearVectorField

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem hasDerivAt_iteratedFDeriv_line {f : E → V} {x : E} (v : E)
    {k : ℕ} (hf : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) f x) :
    HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ k f (x + t • v))
      (fderiv ℝ (iteratedFDeriv ℝ k f) x v) 0 := by
  have hγ : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hDf := (hf.differentiableAt_iteratedFDeriv (by exact_mod_cast k.lt_succ_self)).hasFDerivAt
  exact hDf.comp_hasDerivAt_of_eq 0 hγ (by simp)

private theorem hasDerivAt_iteratedFDeriv_eval_line {f : E → V} {x : E} (v : E)
    {k : ℕ} (hf : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) f x) (w : Fin k → E) :
    HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ k f (x + t • v) w)
      (iteratedFDeriv ℝ (k + 1) f x (Fin.cons v w)) 0 := by
  have h := (ContinuousMultilinearMap.apply ℝ _ _ w).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_iteratedFDeriv_line v hf)
  simp only [ContinuousMultilinearMap.apply_apply] at h
  exact h

private theorem hasDerivAt_iteratedFDeriv_snoc_line {f : E → V} {x : E} (v : E)
    {k : ℕ} (hf : ContDiffAt ℝ ((k + 1 + 1 : ℕ) : ℕ∞ω) f x) (w : Fin k → E)
    (L : E →L[ℝ] E) :
    HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ (k + 1) f (x + t • v)
      (Fin.snoc w (L (x + t • v))))
      (iteratedFDeriv ℝ (k + 1 + 1) f x (Fin.cons v (Fin.snoc w (L x))) +
        iteratedFDeriv ℝ (k + 1) f x (Fin.snoc w (L v))) 0 := by
  let e := continuousMultilinearCurryRightEquiv' ℝ k E V
  let W : (E [×(k + 1)]→L[ℝ] V) →L[ℝ] (E →L[ℝ] V) :=
    (ContinuousMultilinearMap.apply ℝ _ _ w).comp e.toContinuousLinearEquiv.toContinuousLinearMap
  have hγ : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hL := L.hasFDerivAt.comp_hasDerivAt 0 hγ
  have hW := W.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_iteratedFDeriv_line v hf)
  have h := hW.clm_apply hL
  simp only [W, e, Function.comp_apply, zero_smul, add_zero, ContinuousLinearMap.comp_apply,
    ContinuousMultilinearMap.apply_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, continuousMultilinearCurryRightEquiv_apply'] at h
  exact h

/-- Differentiating the vanishing derivative along a linear vector
field expresses every jet entry with that direction using a lower jet. -/
theorem iteratedFDeriv_snoc_eq_of_fderiv_linear_eq_zero {f : E → V} (L : E →L[ℝ] E)
    {x : E} {k : ℕ} (hf : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) f x)
    (hz : ∀ᶠ y in 𝓝 x, fderiv ℝ f y (L y) = 0) (w : Fin k → E) :
    iteratedFDeriv ℝ (k + 1) f x (Fin.snoc w (L x)) =
      - ∑ i : Fin k, iteratedFDeriv ℝ k f x (update w i (L (w i))) := by
  induction k generalizing x with
  | zero =>
    rw [Fin.sum_univ_zero, neg_zero, Fin.snoc_zero, iteratedFDeriv_one_apply]
    exact hz.self_of_nhds
  | succ k ih =>
    let v := w 0
    let w' := Fin.tail w
    have hw : w = Fin.cons v w' := (Fin.cons_self_tail w).symm
    let γ (t : ℝ) := x + t • v
    have hγ : Tendsto γ (𝓝 0) (𝓝 x) := by
      have hc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
      have h := hc.continuousAt (x := (0 : ℝ)).tendsto
      simpa only [γ, zero_smul, add_zero] using h
    have he : ∀ᶠ y in 𝓝 x, iteratedFDeriv ℝ (k + 1) f y (Fin.snoc w' (L y)) =
        - ∑ i : Fin k, iteratedFDeriv ℝ k f y (update w' i (L (w' i))) := by
      filter_upwards [hf.eventually (by simp), eventually_eventually_nhds.2 hz] with y hy hyz
      exact ih (hy.of_le (by exact_mod_cast Nat.le_succ (k + 1))) hyz w'
    have hleft := hasDerivAt_iteratedFDeriv_snoc_line v hf w' L
    have hright : HasDerivAt
        (fun t : ℝ => - ∑ i : Fin k, iteratedFDeriv ℝ k f (γ t) (update w' i (L (w' i))))
        (- ∑ i : Fin k, iteratedFDeriv ℝ (k + 1) f x (Fin.cons v (update w' i (L (w' i))))) 0 :=
      (HasDerivAt.fun_sum fun i _ =>
        hasDerivAt_iteratedFDeriv_eval_line v (hf.of_le (by exact_mod_cast Nat.le_succ (k + 1)))
          (update w' i (L (w' i)))).neg
    have h := hleft.unique (hright.congr_of_eventuallyEq (hγ.eventually he))
    rw [Fin.cons_snoc_eq_snoc_cons] at h
    rw [hw, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.update_cons_zero, Fin.cons_succ, ← Fin.cons_update]
    have hrotate : iteratedFDeriv ℝ (k + 1) f x (Fin.snoc w' (L v)) =
        iteratedFDeriv ℝ (k + 1) f x (Fin.cons (L v) w') := by
      rw [Fin.snoc_eq_cons_rotate]
      exact Langlands.Analysis.iteratedFDeriv_comp_perm_of_contDiffAt hf
        (by exact_mod_cast Nat.le_succ (k + 1)) _ (finRotate (k + 1))
    rw [hrotate] at h
    rw [eq_sub_of_add_eq h]
    abel

end LinearVectorField

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p

/-- The matrix exponential of a signature-skew element lies in the
product unitary group. -/
def unitaryLieMatrixExp (B : A) (hB : productUnitaryInvolution ι n p B = -B) : G :=
  ⟨expUnit A B, by
    apply ((productUnitaryInvolution ι n p).mem_unitary_iff _).2
    change exp B * productUnitaryInvolution ι n p (exp B) = 1
    have hσ : productUnitaryInvolution ι n p (exp B) =
        exp (productUnitaryInvolution ι n p B) :=
      AlgebraInvolution.apply_exp (productUnitaryInvolution ι n p) B
    rw [hσ, hB]
    exact (expUnit A B).val_inv⟩

/-- The infinitesimal action of inverse conjugation by `exp tB`. -/
def unitaryLieCommutator (B : A) : A →L[ℝ] A :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => X * B - B * X
      map_add' := fun X Y => by noncomm_ring
      map_smul' := fun r X => by simp [smul_sub] }

theorem fderiv_apply_unitaryLieCommutator_eq_zero {f : A → ℂ}
    (hinv : ∀ (g : G) X, f (unitaryLieMatrixConjugation g X) = f X)
    {X B : A} (hf : DifferentiableAt ℝ f X)
    (hB : productUnitaryInvolution ι n p B = -B) :
    fderiv ℝ f X (unitaryLieCommutator B X) = 0 := by
  let γ (t : ℝ) : A := exp (t • (-B)) * X * exp (t • B)
  have hpos : HasDerivAt (fun t : ℝ => exp (t • B)) B 0 := by
    have he := hasDerivAt_exp_smul_const B (0 : ℝ)
    simp only [zero_smul, exp_zero, one_mul] at he
    exact he
  have hneg : HasDerivAt (fun t : ℝ => exp (t • (-B))) (-B) 0 := by
    have he := hasDerivAt_exp_smul_const (-B) (0 : ℝ)
    simp only [zero_smul, exp_zero, one_mul] at he
    exact he
  have hγ : HasDerivAt γ (unitaryLieCommutator B X) 0 := by
    change HasDerivAt γ (X * B - B * X) 0
    have he := (hneg.mul_const X).mul hpos
    simp only [zero_smul, exp_zero, one_mul, mul_one, neg_mul] at he
    rw [sub_eq_add_neg, add_comm]
    exact he
  have hd := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp [γ])
  have he (t : ℝ) : f (γ t) = f X := by
    have hBt : productUnitaryInvolution ι n p (t • B) = -(t • B) := by
      rw [AlgebraInvolution.apply_smul, hB, smul_neg]
    have hh := hinv (unitaryLieMatrixExp (t • B) hBt) X
    change f (exp (-(t • B)) * X * exp (t • B)) = f X at hh
    simpa only [γ, smul_neg] using hh
  exact hd.unique ((hasDerivAt_const (0 : ℝ) (f X)).congr_of_eventuallyEq (Eventually.of_forall he))

/-- A commutator direction in an ambient orbital derivative reduces to
one lower derivative order. -/
theorem iteratedFDeriv_unitaryLieMatrixOrbitGroupIntegral_snoc_commutator
    (μ : Measure G) [IsHaarMeasure μ] {F : A → ℂ}
    (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F) (d : ι → Fin n → ℂ)
    (hd : ∀ i, Injective (d i)) {B : A} (hB : productUnitaryInvolution ι n p B = -B)
    {k : ℕ} (w : Fin k → A) :
    let D : A := fun i => Matrix.diagonal (d i)
    let f := unitaryLieMatrixOrbitGroupIntegral μ F
    iteratedFDeriv ℝ (k + 1) f D (Fin.snoc w (unitaryLieCommutator B D)) =
      - ∑ i : Fin k, iteratedFDeriv ℝ k f D (update w i (unitaryLieCommutator B (w i))) := by
  let D : A := fun i => Matrix.diagonal (d i)
  let f := unitaryLieMatrixOrbitGroupIntegral μ F
  have hs : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) f D :=
    (contDiffAt_and_iteratedFDeriv_unitaryLieMatrixOrbitGroupIntegral μ hF hS d hd).1.of_le
      (by exact_mod_cast le_top)
  apply iteratedFDeriv_snoc_eq_of_fderiv_linear_eq_zero _ hs _ w
  filter_upwards [hs.eventually (by simp)] with X hX
  exact fderiv_apply_unitaryLieCommutator_eq_zero
    (unitaryLieMatrixOrbitGroupIntegral_conj μ F) (hX.differentiableAt (by simp)) hB

end

end Langlands.RealReductive
