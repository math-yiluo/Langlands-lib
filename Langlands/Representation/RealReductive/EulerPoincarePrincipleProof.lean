import Langlands.Representation.RealReductive.EulerPoincarePrincipleStatement
import Langlands.Representation.RealReductive.EulerPoincareCochainTrace
import Langlands.Representation.Archimedean.RelativeCohomologyEuler

/-!
# Proof of the Euler–Poincaré principle

With identity maps on the Lie algebra and both coefficients, the compact
cochain trace calculation yields the alternating sum of cochain dimensions.
The Euler identity for the relative complex turns that sum into the
Euler–Poincaré characteristic.
-/

noncomputable section

open Langlands.Archimedean
open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

set_option autoImplicit false

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

set_option maxHeartbeats 1000000 in
/-- The Euler–Poincaré density gives a trace-class operator with the relative
Euler–Poincaré characteristic as trace. -/
theorem eulerPoincarePrinciple (R : RealReductiveGroup 𝔸 G) :
    EulerPoincarePrincipleStatement.{u, v, w, w₂} R := by
  intro F hFin τ dτ hF V hadm ρ dρ hV _
  let := hFin
  let P := R.harishChandraPair
  let π := lieTensorRepresentation dρ dτ
  let r := ρ.tprod τ
  let C (q : ℕ) := P.cochains r π q
  let T (q : ℕ) : Module.End ℂ (C q) := LinearMap.id
  obtain ⟨hC, hTrace⟩ := lefschetzTrace_eq_cochainTrace R F V hadm hV hF
    LinearMap.id (fun _ hx => hx) (ContinuousLinearMap.id ℂ V.Space) LinearMap.id
    (fun _ => rfl) (ContinuousLinearMap.id ℂ F.Space) LinearMap.id (fun _ => rfl) T
    (by intro q c x; rw [TensorProduct.map_id]; rfl)
  let N := Module.finrank ℂ R.complexLieAlgebra
  have hcov := (isGKModule_tensor R.harishChandraPair_isCompatible hV.2.2 hF.2.2).2.2.2
  have htop : Subsingleton (C (N + 1)) :=
    subsingleton_cochains_above_lieDimension R r π (N + 1) (Nat.lt_succ_self N)
  have hEuler := P.sum_finrank_cohomology_eq_sum_finrank_cochains r π hcov hC N htop
  have htr : (∑ q ∈ Finset.range (N + 1), (-1 : ℂ) ^ q * LinearMap.trace ℂ (C q) (T q)) =
      R.eulerPoincare ρ dρ τ dτ := by
    change _ = ∑ q ∈ Finset.range (N + 1), (-1 : ℂ) ^ q *
      (Module.finrank ℂ (P.cohomology r π q) : ℂ)
    rw [hEuler]
    apply Finset.sum_congr rfl
    intro q _
    let c := C q
    let : AddCommGroup c := @Submodule.addCommGroup ℂ _ _ AlternatingMap.instAddCommGroup _ c
    let : Module.Finite ℂ c := hC q
    exact congrArg ((-1 : ℂ) ^ q * ·) (LinearMap.trace_id (R := ℂ) (M := c))
  rw [htr] at hTrace
  simpa only [HasTraceOn, HasIntegratedOperator, HasTwistedTraceOn,
    ContinuousLinearMap.id_apply] using hTrace

end Langlands.RealReductive
