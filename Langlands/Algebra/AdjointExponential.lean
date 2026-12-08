import Langlands.Algebra.FiniteLinearCurve
import Mathlib.Algebra.Lie.AdjointAction.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # Exponentials of inner derivations and the enveloping center -/

noncomputable section

open Function NormedSpace
open scoped Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Algebra

attribute [local instance 100] LieRing.ofAssociativeRing

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

private theorem eq_exponential_apply_of_hasDerivAt (D : V →L[ℂ] V) (f : ℝ → V)
    (hd : ∀ t, HasDerivAt f (D (f t)) t) (t : ℝ) :
    f t = exp (t • D) (f 0) := by
  let : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℂ _
  let R (s : ℝ) : V →L[ℂ] V := exp (s • (-D))
  let g (s : ℝ) : V := R s (f s)
  let r : (V →L[ℂ] V) →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ
  have hg (s : ℝ) : HasDerivAt g 0 s := by
    have he : HasDerivAt R (R s * (-D)) s := hasDerivAt_exp_smul_const (-D) s
    have hr := r.hasFDerivAt.comp_hasDerivAt s he
    have h := hr.clm_apply (hd s)
    change HasDerivAt g (R s (-D (f s)) + R s (D (f s))) s at h
    rwa [map_neg, neg_add_cancel] at h
  have h0 := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  have hr0 : g 0 = f 0 := by simp [g, R]
  rw [hr0] at h0
  have h := congrArg (fun y => exp (t • D) y) h0
  change (exp (t • D) * R t) (f t) = _ at h
  rw [show R t = exp (-(t • D)) by unfold R; rw [smul_neg],
    ← exp_add_of_commute (Commute.refl (t • D)).neg_right, add_neg_cancel, exp_zero] at h
  exact h

end Normed

section Lie

variable {V : Type*} [LieRing V] [LieAlgebra ℂ V] [FiniteDimensional ℂ V]

local notation "Coordinates" => Fin (Module.finrank ℂ V) → ℂ

private local instance : NormedAddCommGroup V :=
  NormedAddCommGroup.induced V Coordinates (Module.finBasis ℂ V).equivFun
    (Module.finBasis ℂ V).equivFun.injective

private local instance : NormedSpace ℂ V :=
  NormedSpace.induced ℂ V Coordinates (Module.finBasis ℂ V).equivFun

private local instance : CompleteSpace V := FiniteDimensional.complete ℂ V

private def continuousAd (X : V) : V →L[ℂ] V :=
  LinearMap.toContinuousLinearMap (LieAlgebra.ad ℂ V X)

private theorem hasDerivAt_exponentialAd (X Y : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • continuousAd X) Y)
      ((continuousAd X) (exp (t • continuousAd X) Y)) t := by
  let T := (ContinuousLinearMap.apply ℂ V Y).restrictScalars ℝ
  exact T.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (continuousAd X) t)

private theorem exponentialAd_map_lie (X Y Z : V) (t : ℝ) :
    exp (t • continuousAd X) ⁅Y, Z⁆ =
      ⁅exp (t • continuousAd X) Y, exp (t • continuousAd X) Z⁆ := by
  let b₀ : V →L[ℂ] V →L[ℂ] V := (LieAlgebra.ad ℂ V).toLinearMap.toContinuousBilinearMap
  let r : (V →L[ℂ] V) →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ
  let b := r.comp (b₀.restrictScalars ℝ)
  let F (s : ℝ) := ⁅exp (s • continuousAd X) Y, exp (s • continuousAd X) Z⁆
  have hF (s : ℝ) : HasDerivAt F (continuousAd X (F s)) s := by
    have h := (b.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exponentialAd X Y s)).clm_apply
      (hasDerivAt_exponentialAd X Z s)
    change HasDerivAt F
      (⁅⁅X, exp (s • continuousAd X) Y⁆, exp (s • continuousAd X) Z⁆ +
        ⁅exp (s • continuousAd X) Y, ⁅X, exp (s • continuousAd X) Z⁆⁆) s at h
    rw [← leibniz_lie] at h
    exact h
  have h := eq_exponential_apply_of_hasDerivAt (continuousAd X) F hF t
  have h0 : F 0 = ⁅Y, Z⁆ := by simp [F, one_apply_eq_self]
  rw [h0] at h
  exact h.symm

/-- The exponential of the adjoint derivation is a Lie algebra endomorphism. -/
def exponentialAd (X : V) (t : ℝ) : V →ₗ⁅ℂ⁆ V where
  toLinearMap := (exp (t • continuousAd X)).toLinearMap
  map_lie' := exponentialAd_map_lie X _ _ t

private theorem exponentialAd_fix (X : V) (t : ℝ) : exponentialAd X t X = X := by
  have h : ∀ s : ℝ, HasDerivAt (fun _ : ℝ => X) (continuousAd X X) s := by
    have hz : continuousAd X X = 0 := lie_self X
    intro s
    rw [hz]
    exact hasDerivAt_const s X
  exact (eq_exponential_apply_of_hasDerivAt (continuousAd X) (fun _ => X) h t).symm

local notation "U" => UniversalEnvelopingAlgebra ℂ V

private theorem exponentialAd_lift_fixes_center (X : V)
    (z : UniversalEnvelopingAlgebra ℂ V) (hz : ∀ a, Commute z a) (t : ℝ) :
    UniversalEnvelopingAlgebra.lift ℂ
      ((UniversalEnvelopingAlgebra.ι ℂ).comp (exponentialAd X t)) z = z := by
  let i : V →ₗ⁅ℂ⁆ U := UniversalEnvelopingAlgebra.ι ℂ
  let φ (s : ℝ) : U →ₐ[ℂ] U := UniversalEnvelopingAlgebra.lift ℂ (i.comp (exponentialAd X s))
  have hφ (s : ℝ) (Y : V) : φ s (i Y) = i (exponentialAd X s Y) :=
    UniversalEnvelopingAlgebra.lift_ι_apply ℂ (i.comp (exponentialAd X s)) Y
  have h0 : φ 0 = AlgHom.id ℂ U := by
    ext Y
    change φ 0 (i Y) = i Y
    rw [hφ]
    apply congrArg i
    change exp ((0 : ℝ) • continuousAd X) Y = Y
    rw [zero_smul, exp_zero, one_apply_eq_self]
  refine enveloping_innerFlow_fixes_center φ (i X) z h0 (fun s => ?_) (fun Y => ?_) hz t
  · rw [hφ, exponentialAd_fix]
  · have hcurve := FiniteLinearDerivative.ofLinearMap i.toLinearMap (hasDerivAt_exponentialAd X Y)
    have hfun : (fun s => φ s (i Y)) = i.toLinearMap ∘ (fun s : ℝ => exp (s • continuousAd X) Y) :=
      funext fun s => hφ s Y
    have hderiv : (fun s => i X * φ s (i Y) - φ s (i Y) * i X) =
        i.toLinearMap ∘ (fun s : ℝ => continuousAd X (exp (s • continuousAd X) Y)) := by
      funext s
      rw [hφ]
      change i X * i (exponentialAd X s Y) - i (exponentialAd X s Y) * i X =
        i ⁅X, exponentialAd X s Y⁆
      rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
    rw [hfun, hderiv]
    exact ⟨hcurve⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ V)

/-- A matrix exponential of an adjoint derivation comes from a Lie algebra
endomorphism whose lift to the enveloping algebra fixes its center. -/
theorem exists_exp_ad_lift (X : V) :
    ∃ B : V →ₗ⁅ℂ⁆ V, LinearMap.toMatrix b b B.toLinearMap =
      exp (LinearMap.toMatrix b b (LieAlgebra.ad ℂ V X)) ∧
      ∀ z : UniversalEnvelopingAlgebra ℂ V, (∀ a, Commute z a) →
        UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp B) z = z := by
  let : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let A : (V →L[ℂ] V) →ₐ[ℂ] Module.End ℂ V :=
    { ContinuousLinearMap.toLinearMapRingHom with commutes' := fun _ => rfl }
  let F : (V →L[ℂ] V) →ₐ[ℂ] Matrix ι ι ℂ := (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp A
  refine ⟨exponentialAd X 1, ?_, fun z hz => exponentialAd_lift_fixes_center X z hz 1⟩
  change F (exp ((1 : ℝ) • continuousAd X)) = exp (F (continuousAd X))
  rw [one_smul]
  exact map_exp F F.toLinearMap.continuous_of_finiteDimensional (continuousAd X)

end Lie

end Langlands.Algebra
