import Langlands.Representation.RealReductive.HilbertSmoothTopology
import Langlands.Representation.RealReductive.ParabolicSubgroups
import Langlands.Representation.RealReductive.AdjointExponential
import Langlands.Representation.RealReductive.CartanRootCharacterContinuous

/-! # The action on smooth Hilbert vectors and differentiation in the word topology -/

set_option autoImplicit false
noncomputable section
open Filter Function MeasureTheory _root_.Topology
open scoped _root_.Topology

namespace Langlands.RealReductive

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v,b} G)

local notation "𝔤" => R.lieAlgebra
namespace HilbertSmooth

local notation "V" => HilbertSmooth R π
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The original group action restricted to all smooth vectors. -/
def action : G →* Module.End ℂ V where
  toFun g :=
    { toFun := fun x => (toSmooth R π).symm ⟨_, action_mem_smoothVectorsFrechet g (toSmooth R π x).2⟩
      map_add' := fun x y => (toSmooth R π).injective (Subtype.ext
        (map_add (π.action g) (toSmooth R π x).val (toSmooth R π y).val))
      map_smul' := fun c x => (toSmooth R π).injective (Subtype.ext
        (map_smul (π.action g) c (toSmooth R π x).val)) }
  map_one' := by
    apply LinearMap.ext
    intro x
    apply (toSmooth R π).injective
    apply Subtype.ext
    change π.action 1 (toSmooth R π x).val = (toSmooth R π x).val
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply (toSmooth R π).injective
    apply Subtype.ext
    change π.action (g * h) (toSmooth R π x).val = π.action g (π.action h (toSmooth R π x).val)
    rw [map_mul]
    rfl

theorem derivative_nil_action (g : G) (x : V) : derivative R π [] (action R π g x) =
    π.action g (derivative R π [] x) := rfl

theorem operator_action (X : 𝔤) (g : G) (x : V) :
    operator R π X (action R π g x) = action R π g (operator R π (R.adjoint g⁻¹ X) x) :=
  (toSmooth R π).injective (Subtype.ext
    (iteratedLieDerivativeFrechet_action g (toSmooth R π x).2 [X]))

theorem operator_eq_sum {d : ℕ} (B : Module.Basis (Fin d) ℝ ↥𝔤) (Y : 𝔤) (x : V) :
    operator R π Y x = ∑ j, B.coord j Y • operator R π (B j) x := by
  let L : V →ₗ[ℂ] π.Space := (derivative R π []).toLinearMap
  have hi : Injective L := fun _ _ h => (toSmooth R π).injective (Subtype.ext h)
  apply hi
  rw [map_sum]
  simp only [LinearMap.map_smul_of_tower]
  have h := congrArg (lieDerivativeLinear (toSmooth R π x).2) (B.sum_repr Y)
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h.symm

theorem derivative_append_action {d : ℕ} (B : Module.Basis (Fin d) ℝ ↥𝔤)
    (w : List 𝔤) (X : 𝔤) (g : G) (x : V) :
    derivative R π (w ++ [X]) (action R π g x) = ∑ j, B.coord j (R.adjoint g⁻¹ X) •
      derivative R π w (action R π g (operator R π (B j) x)) := by
  rw [← derivative_operator, operator_action, operator_eq_sum R π B, map_sum, map_sum]
  simp only [LinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower]

private theorem continuous_adjoint_coord (ℓ : 𝔤 →ₗ[ℝ] ℝ) (X : 𝔤) :
    Continuous fun g : G => ℓ (R.adjoint g X) :=
  (Complex.reCLM.continuous.comp (R.continuous_apply_adjoint (Complex.ofRealCLM.toLinearMap.comp ℓ)
    X)).congr fun _ => Complex.ofReal_re _

theorem continuous_action : Continuous fun p : G × V => action R π p.1 p.2 := by
  rw [continuous_iff]
  intro w
  induction w using List.reverseRecOn with
  | nil => exact π.continuous_action.comp (continuous_fst.prodMk
      ((derivative R π []).continuous.comp continuous_snd))
  | append_singleton w X ih =>
    let B := Module.finBasis ℝ 𝔤
    simp only [derivative_append_action R π B]
    apply continuous_finsetSum
    intro j _
    exact ((continuous_adjoint_coord R (B.coord j) X).comp continuous_fst.inv).smul
      (ih.comp (continuous_fst.prodMk ((continuous_operator R π (B j)).comp continuous_snd)))

private theorem differentiableAt_derivative_action (X : 𝔤) (x : V) (w : List 𝔤) :
    DifferentiableAt ℝ (fun t : ℝ => derivative R π w (action R π (R.exp (t • X)) x)) 0 := by
  induction w using List.reverseRecOn generalizing x with
  | nil => exact (hasDerivAt_action_exp_smul π (hasLieDerivativeFrechet_of_mem
      (toSmooth R π x).2 X) 0).differentiableAt
  | append_singleton w Y ih =>
    let B := Module.finBasis ℝ 𝔤
    simp only [derivative_append_action R π B, ← R.exp_neg, ← smul_neg]
    apply DifferentiableAt.fun_sum
    intro j _
    exact ((B.coord j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      (R.hasDerivAt_adjoint_exp_smul_apply (-X) Y 0)).differentiableAt.smul (ih _)

/-- Coordinatewise differentiability of a curve implies convergence of the difference
quotient to a smooth vector. The empty coordinate identifies this vector. -/
theorem tendsto_of_derivative {f : ℝ → V} {y : V}
    (h : ∀ w, DifferentiableAt ℝ (fun t => derivative R π w (f t)) 0)
    (hy : HasDerivAt (fun t => derivative R π [] (f t)) (derivative R π [] y) 0) :
    Tendsto (fun t : ℝ => t⁻¹ • (f t - f 0)) (𝓝[≠] 0) (𝓝 y) := by
  let F (w : List 𝔤) := deriv (fun t => derivative R π w (f t)) 0
  let q (t : ℝ) := t⁻¹ • (f t - f 0)
  have hq : Tendsto (coordinates R π ∘ q) (𝓝[≠] 0) (𝓝 F) := by
    refine tendsto_pi_nhds.mpr fun w => ?_
    refine (hasDerivAt_iff_tendsto_slope.mp (h w).hasDerivAt).congr' (Eventually.of_forall fun t => ?_)
    change _ = derivative R π w (t⁻¹ • (f t - f 0))
    rw [slope_def_module, sub_zero, ContinuousLinearMap.map_smul_of_tower, map_sub]
  obtain ⟨z, hz⟩ := (isClosedEmbedding_coordinates R π).isClosed_range.mem_of_tendsto hq
    (Eventually.of_forall fun t => ⟨q t, rfl⟩)
  have hzy : z = y := (toSmooth R π).injective (Subtype.ext ((congrFun hz []).trans hy.deriv))
  rw [← hz, hzy] at hq
  exact (isEmbedding_coordinates R π).isInducing.tendsto_nhds_iff.mpr hq

theorem tendsto_action (X : 𝔤) (x : V) :
    Tendsto (fun t : ℝ => t⁻¹ • (action R π (R.exp (t • X)) x - x)) (𝓝[≠] 0)
      (𝓝 (operator R π X x)) := by
  have hd : HasDerivAt (fun t : ℝ => derivative R π [] (action R π (R.exp (t • X)) x))
      (derivative R π [] (operator R π X x)) 0 := by
    have h := hasDerivAt_action_exp_smul π (hasLieDerivativeFrechet_of_mem (toSmooth R π x).2 X) 0
    rw [zero_smul, R.exp_zero, map_one] at h
    exact h
  have h := tendsto_of_derivative R π (f := fun t => action R π (R.exp (t • X)) x)
    (y := operator R π X x) (differentiableAt_derivative_action R π X x) hd
  simp only [zero_smul, R.exp_zero, map_one] at h
  exact h

/-- Operator on the translated vector for a right word on an inverse orbit. -/
def inverseWord : List 𝔤 → V →L[ℂ] V
  | [] => ContinuousLinearMap.id ℂ V
  | X :: w => (inverseWord w).comp ⟨operator R π (-X), continuous_operator R π (-X)⟩

set_option maxHeartbeats 400000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (L : HilbertSmooth R π →L[ℂ] E)

local notation "γ" => R.coverOneParameter (MonoidHom.id G)

theorem hasDerivAt_inverse_action (X : 𝔤) (g : G) (x : V) :
    HasDerivAt (fun t : ℝ => L (action R π (g * γ X (Multiplicative.ofAdd t))⁻¹ x))
      (L (operator R π (-X) (action R π g⁻¹ x))) 0 := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine ((L.continuous.tendsto (operator R π (-X) (action R π g⁻¹ x))).comp (tendsto_action R π (-X) (action R π g⁻¹ x))).congr'
    (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply, slope_def_module, sub_zero, zero_smul, R.exp_zero,
    RealReductiveGroup.coverOneParameter, ParabolicPair.oneParameterLift_id_apply,
    mul_inv_rev, map_mul, Module.End.mul_apply, smul_neg, R.exp_neg, inv_one, map_one,
    Module.End.one_apply, ContinuousLinearMap.map_smul_of_tower, map_sub]

theorem isSmoothAlong_inverse_action (x : V) :
    IsSmoothAlong γ (fun g => L (action R π g⁻¹ x)) := by
  refine ⟨fun w g => L (inverseWord R π w (action R π g⁻¹ x)), rfl, fun w => ?_, fun X w g => ?_⟩
  · exact (L.comp (inverseWord R π w)).continuous.comp ((continuous_action R π).comp
      (continuous_inv.prodMk continuous_const))
  · exact hasDerivAt_inverse_action R π (L.comp (inverseWord R π w)) X g x

theorem iteratedRightDerivative_inverse_action (w : List 𝔤) (g : G) (x : V) :
    iteratedRightDerivative γ w (fun u => L (action R π u⁻¹ x)) g =
      L (inverseWord R π w (action R π g⁻¹ x)) := by
  induction w generalizing g with
  | nil => rfl
  | cons X w ih =>
    simp only [iteratedRightDerivative, rightDerivative, ih]
    exact (hasDerivAt_inverse_action R π (L.comp (inverseWord R π w)) X g x).deriv

end HilbertSmooth
end Langlands.RealReductive
