import Langlands.Shimura.Unitary.HarrisUnitaryFormCochain
import Langlands.Analysis.LinearVectorFieldExtDeriv
import Langlands.Representation.Archimedean.ChevalleyEilenbergAlternating

/-!
# The exterior derivative of invariant forms and the Chevalley–Eilenberg differential

The map `harrisFormCochain`, from invariant forms on the negative-line ball to alternating
maps on the complexified Lie algebra, intertwines the exterior derivative with the
Chevalley–Eilenberg differential of the diagonal Lie action on `C^∞(Δ\G) ⊗ W`
(`chevalleyEilenbergDifferential_harrisFormCochain`). This is the
compatibility of the comparison map of Borel–Wallach, *Continuous cohomology*, VII.2.5 with the
differentials.

On ambient matrices the frame pullback of the exterior derivative is the exterior derivative of
the orbit pullback evaluated on the left-invariant linear vector fields `a ↦ a y`
(`harrisFramePullback_formDerivative`); their brackets are the matrix commutators. Along the
exponential curves the derivative terms are the Lie action on the induced functions
(`harrisUnitaryTensorToInduced_lie_harrisFormCochain`).
-/

noncomputable section

open Matrix Set NormedSpace
open scoped ContDiff Matrix.Norms.Operator Topology TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.Analysis

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "V" => (Fin r → ℂ)
local notation "M" => (I → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
local notation "G" => HarrisUnitaryGroup (r + 1) I d
local notation "S" => HarrisUnitaryLieModel (r + 1) I d
local notation "L" => HarrisUnitaryLieAlgebra (r + 1) I
local notation "v" => harrisUnitaryMatrix (n := r + 1) (I := I) (d := d)
local notation "o" => harrisBallOrigin r
local notation "Ub" => harrisNegativeBallSet r
local notation "RF" => harrisUnitaryLieRealForm (r + 1) I d
local notation "ι" => harrisUnitaryLieModelInclusion (r + 1) I d

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance high] harrisMatrixTupleNormTopology

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]

/-! ## The exterior derivative on ambient matrices -/

omit [DecidableEq I] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F] in
/-- The frame pullback of the exterior derivative of a smooth form on the ball, written with the
derivatives of frame pullbacks along left-invariant directions and matrix commutators, in the
indexing of the Chevalley–Eilenberg differential. -/
theorem harrisFramePullback_formDerivative {q : ℕ} {α : V → V [⋀^Fin q]→L[ℝ] F}
    (hα : ContDiffOn ℝ ∞ α Ub) {a : M} (ha : a ∈ harrisOrbitBallDomain r I d)
    (y : Fin (q + 1) → M) :
    harrisFramePullback d (formDerivative (U := Ub) α) a y =
      (∑ j : Fin (q + 1), ((-1 : ℤ) ^ (j : ℕ)) •
          fderiv ℝ (fun b => harrisFramePullback d α b (Fin.removeNth j y)) a (a * y j)) +
        ∑ j : Fin (q + 1), ∑ i ∈ Finset.univ.filter (fun i : Fin q => (i : ℕ) < j),
          ((-1 : ℤ) ^ (j : ℕ)) • harrisFramePullback d α a
            (Function.update (Fin.removeNth j y) i (y i.castSucc * y j - y j * y i.castSucc)) := by
  have hPa : harrisOrbitMap d a ∈ Ub := ha.2
  have hdiff : DifferentiableAt ℝ (harrisOrbitPullback d α) a :=
    ((contDiffOn_harrisOrbitPullback hα).contDiffAt
      (isOpen_harrisOrbitBallDomain.mem_nhds ha)).differentiableAt (by simp)
  have hP : ContDiffAt ℝ ∞ (harrisOrbitMap d) a :=
    contDiffOn_harrisOrbitMap.contDiffAt (isOpen_harrisOrbitDomain.mem_nhds ha.1)
  have hαd : DifferentiableAt ℝ α (harrisOrbitMap d a) :=
    (hα.contDiffAt ((isOpen_harrisNegativeBallSet r).mem_nhds hPa)).differentiableAt (by simp)
  have hpull : extDeriv (harrisOrbitPullback d α) a =
      harrisOrbitPullback d (formDerivative (U := Ub) α) a := by
    have h := extDeriv_pullback hαd hP (by simp)
    have hf : formDerivative (U := Ub) α (harrisOrbitMap d a) = extDeriv α (harrisOrbitMap d a) := by
      rw [formDerivative, indicator_of_mem hPa]
    change _ = (formDerivative (U := Ub) α (harrisOrbitMap d a)).compContinuousLinearMap
      (fderiv ℝ (harrisOrbitMap d) a)
    rw [hf]
    exact h
  let T : Fin (q + 1) → M →L[ℝ] M := fun k => (ContinuousLinearMap.mul ℝ M).flip (y k)
  have h := extDeriv_apply_linearVectorField hdiff T
  have hL : harrisFramePullback d (formDerivative (U := Ub) α) a y =
      extDeriv (harrisOrbitPullback d α) a (fun k => T k a) := by
    rw [hpull]
    rfl
  rw [hL, h]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hu : Function.update (Fin.removeNth j fun k => T k a) i
      (T j (T i.castSucc a) - T i.castSucc (T j a)) =
      fun k => a * Function.update (Fin.removeNth j y) i
        (y i.castSucc * y j - y j * y i.castSucc) k := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [Function.update_self, T, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.mul_apply', mul_sub, mul_assoc]
    · simp only [Function.update_of_ne hk, Fin.removeNth, T, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.mul_apply']
  rw [hu]
  rfl

/-! ## The Lie action on cochains of invariant forms -/

variable {W : Type} [AddCommGroup W] [Module ℂ W]
  {Δ : Subgroup (HarrisUnitaryGroup (r + 1) I d)}
  {ρ : Representation ℂ (HarrisUnitaryGroup (r + 1) I d) W} {e : W ≃ₗ[ℂ] F}
  {ξ : HarrisUnitaryLieAlgebra (r + 1) I →ₗ⁅ℂ⁆ Module.End ℂ W} [Module.Finite ℂ W]
  (hξ : IsHarrisUnitaryDifferential ρ ξ)

local notation "Q" => harrisUnitarySmoothQuotient (r + 1) I d Δ

/-- Two tensors whose induced functions have the same scalar coefficients are equal. -/
theorem harrisUnitaryTensorToInduced_ext_dual {t t' : Q ⊗[ℂ] W}
    (h : ∀ (g : G) (ℓ : W →ₗ[ℂ] ℂ), ℓ ((harrisUnitaryTensorToInduced hξ t).val g) =
      ℓ ((harrisUnitaryTensorToInduced hξ t').val g)) : t = t' := by
  refine harrisUnitaryTensorToInduced_ext hξ fun g => ?_
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub, sub_eq_zero]
  exact h g ℓ

/-- The Lie action of a real tangent on the cochain of an invariant form, evaluated at `g`, is
the derivative of the frame pullback at `g` in the left-invariant direction. -/
theorem harrisUnitaryTensorToInduced_lie_harrisFormCochain {q : ℕ}
    (α : harrisInvariantForms Δ ρ e q) (Y : S) (z : Fin q → S) (g : G) (ℓ : W →ₗ[ℂ] ℂ) :
    ℓ ((harrisUnitaryTensorToInduced hξ (lieTensorRepresentation (harrisUnitarySmoothLieAction Δ)
        ξ (ι Y) (harrisFormCochain Δ e hξ q α (fun k => ι (z k))))).val g) =
      ℓ (e.symm (fderiv ℝ (fun b => harrisFramePullback d α.1 b (fun k => (z k : M))) (v g)
        (v g * (Y : M)))) := by
  let u := harrisFormCochain Δ e hξ q α (fun k => ι (z k))
  let ℓc : F →L[ℝ] ℂ :=
    (LinearMap.toContinuousLinearMap (ℓ ∘ₗ (e.symm : F →ₗ[ℂ] W))).restrictScalars ℝ
  let B : M → F := fun b => harrisFramePullback d α.1 b (fun k => (z k : M))
  have hBon : ContDiffOn ℝ ∞ B (harrisOrbitBallDomain r I d) :=
    (ContinuousAlternatingMap.apply ℝ M F (fun k => (z k : M))).contDiff.comp_contDiffOn
      (contDiffOn_harrisFramePullback α.2.1)
  have hB : DifferentiableAt ℝ B (v g) :=
    (hBon.contDiffAt (isOpen_harrisOrbitBallDomain.mem_nhds
      (harrisUnitaryMatrix_mem_harrisOrbitBallDomain g))).differentiableAt (by simp)
  have hc : HasDerivAt (fun t : ℝ => v g * v (harrisUnitaryExp (r + 1) I d (t • Y)))
      (v g * (Y : M)) 0 :=
    (isHarrisUnitaryTangent_exp Y).hasDerivAt_matrix.const_mul (v g)
  have hc0 : v g = v g * v (harrisUnitaryExp (r + 1) I d ((0 : ℝ) • Y)) := by
    rw [zero_smul, harrisUnitaryExp_zero]
    exact (mul_one _).symm
  have h2 := (ℓc.hasFDerivAt.comp (v g) hB.hasFDerivAt).comp_hasDerivAt_of_eq 0 hc hc0
  have h1 := hasDerivAt_harrisUnitaryTensorToInduced hξ (isHarrisUnitaryTangent_exp Y) u g ℓ
  have h2' : HasDerivAt (fun t : ℝ => ℓ ((harrisUnitaryTensorToInduced hξ u).val
      (g * harrisUnitaryExp (r + 1) I d (t • Y))))
      (ℓc (fderiv ℝ B (v g) (v g * (Y : M)))) 0 := by
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    change ℓ ((harrisUnitaryTensorToInduced hξ
      (harrisFormCochain Δ e hξ q α (fun k => ι (z k)))).val _) = _
    rw [harrisUnitaryTensorToInduced_harrisFormCochain_incl]
    rfl
  exact h1.unique h2'

/-! ## The differential identity -/

/-- The cochain of the exterior derivative of an invariant form is the Chevalley–Eilenberg
differential of the cochain of the form, for the diagonal Lie action on `C^∞(Δ\G) ⊗ W`. -/
theorem chevalleyEilenbergDifferential_harrisFormCochain {q : ℕ}
    (α : harrisInvariantForms Δ ρ e q)
    (hdα : formDerivative (U := Ub) α.1 ∈ harrisInvariantForms Δ ρ e (q + 1)) :
    chevalleyEilenbergDifferential (lieTensorRepresentation (harrisUnitarySmoothLieAction Δ) ξ) q
        (harrisFormCochain Δ e hξ q α) =
      ⇑(harrisFormCochain Δ e hξ (q + 1) ⟨formDerivative (U := Ub) α.1, hdα⟩) := by
  let _ : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  rw [← coe_chevalleyEilenbergAlternating]
  refine congrArg DFunLike.coe ((RF).alternating_ext (N' := Q ⊗[ℂ] W) fun y => ?_)
  rw [chevalleyEilenbergAlternating_apply, chevalleyEilenbergDifferential_apply]
  refine harrisUnitaryTensorToInduced_ext_dual hξ fun g ℓ => ?_
  let ℓc : F →L[ℝ] ℂ :=
    (LinearMap.toContinuousLinearMap (ℓ ∘ₗ (e.symm : F →ₗ[ℂ] W))).restrictScalars ℝ
  let y' : Fin (q + 1) → M := fun k => (y k : M)
  have hR : ℓ ((harrisUnitaryTensorToInduced hξ (harrisFormCochain Δ e hξ (q + 1)
      ⟨formDerivative (U := Ub) α.1, hdα⟩ (fun k => (RF).incl (y k)))).val g) =
      ℓc (harrisFramePullback d (formDerivative (U := Ub) α.1) (v g) y') := by
    have hy : (fun k => (RF).incl (y k)) = fun k => ι (y k) := rfl
    rw [hy, harrisUnitaryTensorToInduced_harrisFormCochain_incl]
    rfl
  refine Eq.trans ?_ hR.symm
  rw [harrisFramePullback_formDerivative α.2.1 (harrisUnitaryMatrix_mem_harrisOrbitBallDomain g)]
  let Φ : Q ⊗[ℂ] W →ₗ[ℂ] ℂ := ℓ ∘ₗ ((LinearMap.proj g).comp
    ((harrisUnitarySmoothInduced Δ ρ).subtype.comp (harrisUnitaryTensorToInduced hξ)))
  change Φ _ = _
  refine (map_add Φ _ _).trans (Eq.trans ?_ (map_add ℓc _ _).symm)
  refine congrArg₂ (· + ·) ?_ ?_
  · refine (map_sum Φ _ _).trans (Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
      (map_sum ℓc _ _).symm)
    refine (map_zsmul Φ _ _).trans (Eq.trans ?_ (map_zsmul ℓc _ _).symm)
    refine congrArg _ ?_
    exact harrisUnitaryTensorToInduced_lie_harrisFormCochain hξ α (y j) (Fin.removeNth j y) g ℓ
  · refine (map_sum Φ _ _).trans (Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
      (map_sum ℓc _ _).symm)
    refine (map_sum Φ _ _).trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (map_sum ℓc _ _).symm)
    refine (map_zsmul Φ _ _).trans (Eq.trans ?_ (map_zsmul ℓc _ _).symm)
    refine congrArg _ ?_
    let w : Fin q → S := Function.update (Fin.removeNth j y) i
      ⟨y' i.castSucc * y' j - y' j * y' i.castSucc,
        commutator_mem_harrisUnitaryLieModel (y i.castSucc).property (y j).property⟩
    have hx : Function.update (Fin.removeNth j fun k => (RF).incl (y k)) i
        ⁅(RF).incl (y i.castSucc), (RF).incl (y j)⁆ = fun k => ι (w k) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp only [Function.update_self, w]
        rfl
      · simp only [Function.update_of_ne hk, w]
        rfl
    have hw : (fun k => (w k : M)) = Function.update (Fin.removeNth j y') i
        (y' i.castSucc * y' j - y' j * y' i.castSucc) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp only [Function.update_self, w]
      · simp only [Function.update_of_ne hk, w]
        rfl
    refine (congrArg (fun x => Φ (harrisFormCochain Δ e hξ q α x)) hx).trans ?_
    refine Eq.trans ?_ (congrArg (fun x => ℓc (harrisFramePullback d α.1 (v g) x)) hw)
    change ℓ ((harrisUnitaryTensorToInduced hξ
      (harrisFormCochain Δ e hξ q α (fun k => ι (w k)))).val g) = _
    exact (congrArg ℓ (harrisUnitaryTensorToInduced_harrisFormCochain_incl hξ α w g)).trans rfl

end Langlands.Shimura
