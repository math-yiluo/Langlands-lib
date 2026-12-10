import Langlands.Representation.RealReductive.MatrixInvolutionTwistCompatibilityStatement

open Langlands.LinearLieGroup Langlands.Shimura
open scoped TensorProduct

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- The negative algebra involution is the differential of the automorphism of units,
and its scalar extension is compatible with the compact pair. -/
theorem matrixInvolutionTwistCompatibility : MatrixInvolutionTwistCompatibilityStatement.{u, v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R σ θ hθ hcomm
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  have hval (a : 𝔸ˣ) : (σ.inverseUnits a : 𝔸) = σ (↑a⁻¹ : 𝔸) := rfl
  have hExp (X : R.lieAlgebra) :
      (R.toUnits (θ (R.exp X)) : 𝔸) = NormedSpace.exp (-σ (X : 𝔸)) := by
    rw [hθ, hval, R.toUnits_exp, coe_expUnit_inv, involution_apply_exp]
    rw [show σ (-(X : 𝔸)) = -σ (X : 𝔸) from σ.linear.map_neg _]
  have hLie (X : R.lieAlgebra) : -σ (X : 𝔸) ∈ R.lieAlgebra := by
    rw [R.mem_lieAlgebra]
    intro t
    refine ⟨θ (R.exp (t • X)), ?_⟩
    rw [hExp]
    change NormedSpace.exp (-σ (t • (X : 𝔸))) = NormedSpace.exp (t • -σ (X : 𝔸))
    rw [σ.apply_smul, smul_neg]
  let D₀ : R.lieAlgebra →ₗ⁅ℝ⁆ R.lieAlgebra :=
    { toFun := fun X => ⟨-σ (X : 𝔸), hLie X⟩
      map_add' := fun X Y => Subtype.ext (by
        change -σ ((X : 𝔸) + Y) = -σ (X : 𝔸) + -σ (Y : 𝔸)
        rw [σ.apply_add, neg_add])
      map_smul' := fun t X => Subtype.ext (by
        change -σ (t • (X : 𝔸)) = t • -σ (X : 𝔸)
        rw [σ.apply_smul, smul_neg])
      map_lie' := fun {X Y} => Subtype.ext (by
        change -σ ((X : 𝔸) * Y - (Y : 𝔸) * X) =
          (-σ (X : 𝔸)) * (-σ (Y : 𝔸)) - (-σ (Y : 𝔸)) * (-σ (X : 𝔸))
        rw [show σ ((X : 𝔸) * Y - (Y : 𝔸) * X) =
          σ ((X : 𝔸) * Y) - σ ((Y : 𝔸) * X) from σ.linear.map_sub _ _,
          σ.apply_mul, σ.apply_mul, neg_sub, neg_mul_neg, neg_mul_neg]) }
  have hD₀ (X : R.lieAlgebra) : (D₀ X : 𝔸) = -σ (X : 𝔸) := rfl
  let DR := LieAlgebra.ExtendScalars.map (AlgHom.id ℝ ℂ) D₀
  have hDR (X : R.complexLieAlgebra) : D₀.toLinearMap.baseChange ℂ X = DR X := by
    induction X using TensorProduct.inductionOn with
    | tmul z X => rfl
    | add X Y hX hY => rw [map_add, map_add, hX, hY]
  let D : R.complexLieAlgebra →ₗ⁅ℂ⁆ R.complexLieAlgebra :=
    { D₀.toLinearMap.baseChange ℂ with
      map_lie' := fun {X Y} => by
        change D₀.toLinearMap.baseChange ℂ ⁅X, Y⁆ =
          ⁅D₀.toLinearMap.baseChange ℂ X, D₀.toLinearMap.baseChange ℂ Y⁆
        simpa only [hDR] using DR.map_lie X Y }
  have hcommUnits (a : 𝔸ˣ) : R.cartanUnits (σ.inverseUnits a) =
      σ.inverseUnits (R.cartanUnits a) := by
    change R.dagger.units ((σ.units a⁻¹)⁻¹) = σ.units ((R.dagger.units a⁻¹)⁻¹)
    simp only [← AlgebraInvolution.units_inv, inv_inv]
    exact Units.ext (hcomm (a : 𝔸))
  let θK : R.maximalCompact →* R.maximalCompact :=
    { toFun := fun k => ⟨θ (k : G), (R.mem_maximalCompact_iff_cartanUnits _).mpr (by
        rw [hθ, hcommUnits, (R.mem_maximalCompact_iff_cartanUnits _).mp k.property])⟩
      map_one' := Subtype.ext (map_one θ)
      map_mul' := fun k l => Subtype.ext (map_mul θ (k : G) (l : G)) }
  have hD₀K (X : R.lieAlgebra) (hX : X ∈ R.realKAlgebra) : D₀ X ∈ R.realKAlgebra := by
    rw [R.mem_realKAlgebra] at hX ⊢
    rw [hD₀, show R.dagger (-σ (X : 𝔸)) = -R.dagger (σ (X : 𝔸)) from
      R.dagger.linear.map_neg _, hcomm, hX, show σ (-(X : 𝔸)) = -σ (X : 𝔸) from
        σ.linear.map_neg _]
  have hAd (k : R.maximalCompact) (X : R.lieAlgebra) :
      D₀ (R.maximalCompactAdjoint k X) = R.maximalCompactAdjoint (θK k) (D₀ X) := by
    apply Subtype.ext
    rw [hD₀, R.coe_maximalCompactAdjoint, R.coe_maximalCompactAdjoint, hD₀]
    change -σ ((R.toUnits (k : G) : 𝔸) * (X : 𝔸) * (↑(R.toUnits (k : G))⁻¹ : 𝔸)) =
      (R.toUnits (θ (k : G)) : 𝔸) * (-σ (X : 𝔸)) * (↑(R.toUnits (θ (k : G)))⁻¹ : 𝔸)
    simp only [hθ, ← map_inv, hval, inv_inv, σ.apply_mul, mul_neg, neg_mul, mul_assoc]
  refine ⟨θK, D₀, D, fun _ => rfl, hD₀, fun _ => rfl, ?_, ?_, ?_⟩
  · intro X
    apply R.toUnits_injective
    apply Units.ext
    rw [hExp, R.coe_toUnits_exp, hD₀]
  · intro X hX
    change X ∈ R.kAlgebra.toSubmodule at hX
    change D X ∈ R.kAlgebra.toSubmodule
    rw [R.kAlgebra_toSubmodule_eq_span] at hX ⊢
    induction hX using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨Y, hY, rfl⟩ := hX
      exact Submodule.subset_span ⟨D₀ Y, hD₀K Y hY, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add X Y _ _ hX hY => rw [map_add]; exact Submodule.add_mem _ hX hY
    | smul z X _ hX => rw [map_smul]; exact Submodule.smul_mem _ z hX
  · intro k X
    induction X using TensorProduct.inductionOn with
    | tmul z X =>
      change z ⊗ₜ[ℝ] D₀ (R.maximalCompactAdjoint k X) =
        z ⊗ₜ[ℝ] R.maximalCompactAdjoint (θK k) (D₀ X)
      rw [hAd]
    | add X Y hX hY => simp only [map_add, hX, hY]

end Langlands.RealReductive
