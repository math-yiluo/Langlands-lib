import Langlands.Representation.Archimedean.AdmissibleGKInflation
import Langlands.Representation.Archimedean.IsotypicMultiplicitySpace
import Langlands.Shimura.PEL.HarrisKottwitzMatrixPacket
import Langlands.Shimura.PEL.HarrisKottwitzMatrixProduct

/-! # Admissibility of the distinguished matrix multiplicity action -/

noncomputable section

open Langlands.Archimedean
open scoped BigOperators Matrix TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 60000

namespace Langlands.Shimura.KottwitzReal

variable (n : ℕ) {I : Type*} [DecidableEq I] (d : I)

local notation "U" => ↥(HarrisUnitaryGroup n I d)
local notation "U₁" => ↥(HarrisUnitaryGroup n Unit ())
local notation "K" => harrisUnitaryCompact n I d
local notation "K₁" => harrisUnitaryCompact n Unit ()
local notation "J" => harrisMatrixCompactComplement n d
local notation "inc" => (harrisFactorInclusion n d : U₁ →* U)
local notation "product" => harrisMatrixUnitaryProductEquiv n d

private theorem compactProjection_mem (k : K) : ((product).symm k.val).1 ∈ K₁ := by
  obtain ⟨a, ha, c, hc, h⟩ := harrisMatrixUnitaryProduct_factors n d k.val k.property
  have hp : (product).symm k.val = (a, ⟨c, hc⟩) := (product).symm_apply_eq.mpr h
  rw [hp]
  exact ha

private def compactProjection : K →* K₁ :=
  (((MonoidHom.fst U₁ J).comp (product).symm.toMonoidHom).comp (K).subtype).codRestrict K₁
    (compactProjection_mem n d)

private def complementProjection : K →* J :=
  ((MonoidHom.snd U₁ J).comp (product).symm.toMonoidHom).comp (K).subtype

private theorem continuous_compactProjection : Continuous (compactProjection n d) :=
  ((product).symm.continuous.fst.comp continuous_subtype_val).subtype_mk _

private theorem continuous_complementProjection : Continuous (complementProjection n d) :=
  (product).symm.continuous.snd.comp continuous_subtype_val

private theorem compact_recombine (k : K) :
    inc (compactProjection n d k).val * (complementProjection n d k).val = (k : U) :=
  (product).apply_symm_apply k.val

variable (R : HarrisMatrixRealRepresentation n I d) {m : ℕ}
  (τ : harrisMatrixCompactComplement n d →* Matrix (Fin m) (Fin m) ℂ)

local notation "actionR" => R.action
local notation "M" => multiplicitySpace actionR J τ
local notation "α" => multiplicityAction actionR J τ inc (harrisMatrixCompactComplement_commute n d)
local notation "κ" => harrisMatrixCompactAction n I d actionR
local notation "κ₁" => harrisMatrixCompactAction n Unit () α
local notation "W" => (Fin m → ℂ)

private local instance : Module ℂ ↥M := (M).module

/-- The distinguished multiplicity action of a continuous compact-complement type
in a signature-matrix Hilbert realization is admissible. -/
def HarrisMatrixMultiplicityAdmissibilityStatement : Prop :=
  Continuous τ → IsAdmissibleGKModule (κ₁)

theorem harrisMatrixMultiplicityAdmissibility_statement :
    HarrisMatrixMultiplicityAdmissibilityStatement n d R τ := by
  intro hτ r η hη
  let η₀ : Representation ℂ K (Fin r → ℂ) :=
    (Matrix.toLinAlgEquiv').toMonoidHom.comp (η.comp (compactProjection n d))
  let τ₀ : Representation ℂ K W :=
    (Matrix.toLinAlgEquiv').toMonoidHom.comp (τ.comp (complementProjection n d))
  let source := η₀.tprod τ₀
  have source_tmul (k : K) (u : Fin r → ℂ) (v : W) :
      source k (u ⊗ₜ[ℂ] v) =
        (η (compactProjection n d k) *ᵥ u) ⊗ₜ[ℂ] (τ (complementProjection n d k) *ᵥ v) := by
    simp only [source, Representation.tprod_apply, TensorProduct.map_tmul]
    rfl
  have source_continuous (w : (Fin r → ℂ) ⊗[ℂ] W)
      (ℓ : ((Fin r → ℂ) ⊗[ℂ] W) →ₗ[ℂ] ℂ) : Continuous fun k => ℓ (source k w) := by
    induction w using TensorProduct.inductionOn with
    | tmul u v =>
        simp_rw [source_tmul]
        let B : (Fin r → ℂ) →L[ℂ] W →L[ℂ] ℂ :=
          LinearMap.toContinuousLinearMap
            (LinearMap.toContinuousLinearMap.toLinearMap.comp (TensorProduct.curry ℓ))
        change Continuous fun k : K =>
          B (η (compactProjection n d k) *ᵥ u) (τ (complementProjection n d k) *ᵥ v)
        exact B.continuous₂.comp₂
          ((hη.comp (continuous_compactProjection n d)).matrix_mulVec continuous_const)
          ((hτ.comp (continuous_complementProjection n d)).matrix_mulVec continuous_const)
    | add _ _ h₁ h₂ =>
        simp only [map_add]
        exact h₁.add h₂
  have _ : FiniteDimensional ℂ (source.IntertwiningMap κ) :=
    finiteDimensional_intertwiningMap_of_isAdmissible source κ source_continuous R.admissible
  let e := multiplicitySpaceEquiv actionR J τ
  let ev : ↥M →ₗ[ℂ] W →ₗ[ℂ] R.Space := (Submodule.subtype _).comp e.toLinearMap
  have ev_apply (x : M) (v : W) : ev x v = ∑ i, v i • x.val i := by
    change Fintype.linearCombination ℂ (fun i => x.val i) v = _
    rw [Fintype.linearCombination_apply]
  have ev_factor (a : U₁) (x : M) (v : W) : ev (α a x) v = actionR (inc a) (ev x v) := by
    rw [ev_apply, ev_apply]
    simp only [multiplicityAction_apply, map_sum, map_smul]
  have ev_complement (c : J) (x : M) (v : W) : ev x (τ c *ᵥ v) = actionR c.val (ev x v) :=
    (e x).property c v
  let S := gkIntertwiners κ₁ r η
  let evalTensor (F : S) : ((Fin r → ℂ) ⊗[ℂ] W) →ₗ[ℂ] R.Space :=
    TensorProduct.lift (ev.comp F.val)
  have evalTensor_tmul (F : S) (u : Fin r → ℂ) (v : W) :
      evalTensor F (u ⊗ₜ[ℂ] v) = ev (F.val u) v := rfl
  let embed : ↥S →ₗ[ℂ] source.IntertwiningMap κ :=
    { toFun := fun F =>
        { toLinearMap := evalTensor F
          isIntertwining' := fun k => TensorProduct.ext' fun u v => by
            change evalTensor F (source k (u ⊗ₜ[ℂ] v)) = κ k (evalTensor F (u ⊗ₜ[ℂ] v))
            rw [source_tmul, evalTensor_tmul, evalTensor_tmul]
            have hF := F.property (compactProjection n d k) u
            change F.val (η (compactProjection n d k) *ᵥ u) =
              α (compactProjection n d k).val (F.val u) at hF
            rw [hF, ev_factor, ev_complement]
            change actionR (inc (compactProjection n d k).val)
              (actionR (complementProjection n d k).val (ev (F.val u) v)) =
                actionR k.val (ev (F.val u) v)
            rw [← mul_apply_eq_comp, ← map_mul, compact_recombine] }
      map_add' := fun F F' => Representation.IntertwiningMap.ext <|
        TensorProduct.ext' fun u v => by
          change evalTensor (F + F') (u ⊗ₜ[ℂ] v) =
            evalTensor F (u ⊗ₜ[ℂ] v) + evalTensor F' (u ⊗ₜ[ℂ] v)
          simp only [evalTensor_tmul, Submodule.coe_add, LinearMap.add_apply, map_add]
      map_smul' := fun c F => Representation.IntertwiningMap.ext <|
        TensorProduct.ext' fun u v => by
          change evalTensor (c • F) (u ⊗ₜ[ℂ] v) = c • evalTensor F (u ⊗ₜ[ℂ] v)
          simp only [evalTensor_tmul, Submodule.coe_smul, LinearMap.smul_apply, map_smul] }
  refine Module.Finite.of_injective embed fun F F' h => Subtype.ext (LinearMap.ext fun u => ?_)
  apply e.injective
  refine Subtype.ext (LinearMap.ext fun v => ?_)
  exact congrArg (fun T : source.IntertwiningMap κ => T (u ⊗ₜ[ℂ] v)) h

end Langlands.Shimura.KottwitzReal
