import Langlands.Representation.Shahidi.LeviCoefficientInducingMap
import Langlands.Representation.Shahidi.LeviJacquetTruncation
import Langlands.Representation.Shahidi.LocalCoefficientPadic

/-!
# Inducing maps and Levi Jacquet integrals

On the successive block models, an induced map acts on the two inducing
factors of the evaluation at each cell point. This gives a pullback formula
for Levi-stabilized Jacquet functionals.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {m n : ℕ}

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
private local instance : MeasurableSpace F.Carrier := borel _

variable {V₁ V₂ W₁ W₂ : Type uV}
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
  {π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁}
  {π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂}
  {σ₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) W₁}
  {σ₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W₂}
  (a₁ : π₁.IntertwiningMap σ₁) (a₂ : π₂.IntertwiningMap σ₂)

set_option maxHeartbeats 800000 in
/-- The map of actual two-block normalized products induced by the two
intertwiners of the factors. -/
def twoBlockInducedMap :
    (twoBlockInduced F m n π₁ π₂).IntertwiningMap (twoBlockInduced F m n σ₁ σ₂) :=
  F.canonicalTopologicalData.normalizedParabolicInducedMap (twoBlockShape m n)
    (pairIntertwiningMap (Nat.add_one_pos m) (Nat.add_one_pos n) a₁ a₂)

set_option maxHeartbeats 800000 in
/-- Evaluation commutes with the map on the two coefficient factors. -/
theorem twoBlockEval_inducedMap
    (f : TwoBlockInducedCarrier F m n π₁ π₂) (g : GeneralLinear (m + 1 + (n + 1)) F.Carrier) :
    twoBlockEval F m n σ₁ σ₂ (twoBlockInducedMap F a₁ a₂ f) g =
      pairIntertwiningMap (Nat.add_one_pos m) (Nat.add_one_pos n) a₁ a₂
        (twoBlockEval F m n π₁ π₂ f g) := rfl

variable (ψ : UnitaryAdditiveCharacter F.Carrier)
  (μ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier))

set_option maxHeartbeats 800000 in
/-- The stabilized integral after applying the inducing maps equals the
integral using the two pulled-back inducing forms. -/
theorem hasLeviJacquetIntegral_twoBlockInducedMap_iff
    (k₁ : W₁ →ₗ[ℂ] ℂ) (k₂ : W₂ →ₗ[ℂ] ℂ)
    (f : TwoBlockInducedCarrier F m n π₁ π₂) (z : ℂ) :
    HasLeviJacquetIntegral m n ψ (pairFunctional k₁ k₂) μ
      (twoBlockEval F m n σ₁ σ₂ (twoBlockInducedMap F a₁ a₂ f)) z ↔
    HasLeviJacquetIntegral m n ψ
      (pairFunctional (k₁.comp a₁.toLinearMap) (k₂.comp a₂.toLinearMap)) μ
      (twoBlockEval F m n π₁ π₂ f) z := by
  have hforms := pairFunctional_comp_pairIntertwiningMap
    (Nat.add_one_pos m) (Nat.add_one_pos n) a₁ a₂ k₁ k₂
  have hintegrands :
      jacquetIntegrand m n ψ (pairFunctional k₁ k₂)
        (twoBlockEval F m n σ₁ σ₂ (twoBlockInducedMap F a₁ a₂ f)) =
      jacquetIntegrand m n ψ
        (pairFunctional (k₁.comp a₁.toLinearMap) (k₂.comp a₂.toLinearMap))
        (twoBlockEval F m n π₁ π₂ f) := by
    funext x
    let g := twoBlockCellPoint F m n x
    have he := congrArg (pairFunctional k₁ k₂) (twoBlockEval_inducedMap F a₁ a₂ f g)
    have hform := LinearMap.congr_fun hforms (twoBlockEval F m n π₁ π₂ f g)
    exact congrArg (intertwiningJacquetKernel m n ψ x * ·) (he.trans hform)
  unfold HasLeviJacquetIntegral
  exact iff_of_eq (congrArg (fun φ => HasActionStableIntegral
    (upperUnipotent (n + 1) F.Carrier × upperUnipotent (m + 1) F.Carrier) μ φ z) hintegrands)

set_option maxHeartbeats 1100000 in
/-- A scalar identity in each inducing slot gives the product of those
scalars on the outer Levi Jacquet functional. -/
theorem twoBlockLeviJacquetFunctional_inducedMap
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ)
    (k₁ : W₁ →ₗ[ℂ] ℂ) (k₂ : W₂ →ₗ[ℂ] ℂ) (c₁ c₂ : ℂ)
    (h₁ : k₁.comp a₁.toLinearMap = c₁ • ℓ₁) (h₂ : k₂.comp a₂.toLinearMap = c₂ • ℓ₂)
    (J : TwoBlockInducedCarrier F m n π₁ π₂ →ₗ[ℂ] ℂ)
    (J' : TwoBlockInducedCarrier F m n σ₁ σ₂ →ₗ[ℂ] ℂ)
    (hJ : ∀ f, HasLeviJacquetIntegral m n ψ (pairFunctional ℓ₁ ℓ₂) μ
      (twoBlockEval F m n π₁ π₂ f) (J f))
    (hJ' : ∀ f, HasLeviJacquetIntegral m n ψ (pairFunctional k₁ k₂) μ
      (twoBlockEval F m n σ₁ σ₂ f) (J' f)) :
    J'.comp (twoBlockInducedMap F a₁ a₂).toLinearMap = (c₁ * c₂) • J := by
  apply LinearMap.ext
  intro f
  have hp := (hasLeviJacquetIntegral_twoBlockInducedMap_iff F a₁ a₂ ψ μ k₁ k₂ f
    (J' (twoBlockInducedMap F a₁ a₂ f))).mp (hJ' (twoBlockInducedMap F a₁ a₂ f))
  rw [h₁, h₂, pairFunctional_smul_left, pairFunctional_smul_right, smul_smul] at hp
  have hq : HasLeviJacquetIntegral m n ψ ((c₁ * c₂) • pairFunctional ℓ₁ ℓ₂) μ
      (twoBlockEval F m n π₁ π₂ f) ((c₁ * c₂) • J f) := by
    apply HasActionStableIntegral.congr (HasActionStableIntegral.smul (hJ f) (c₁ * c₂))
    intro x
    simp only [Pi.smul_apply, jacquetIntegrand_apply, LinearMap.smul_apply, smul_eq_mul]
    exact mul_left_comm _ _ _
  exact HasActionStableIntegral.unique
    (leviJacquet_commonAdmissibleTruncations F (n + 1) (m + 1)) hp hq

end Langlands.Shahidi
