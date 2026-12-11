import Langlands.Representation.RealReductive.CartanRegularFactors
import Langlands.Representation.RealReductive.RhoCoverWeylTranslate

/-! # Complex conjugation of Cartan roots and characters -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open scoped TensorProduct

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {α : 𝔥 →ₗ[ℝ] ℂ}

private def complexLieConj (R : RealReductiveGroup 𝔸 G) :
    R.complexLieAlgebra →ₗ[ℝ] R.complexLieAlgebra :=
  TensorProduct.map (Complex.conjAe.toLinearMap) LinearMap.id

@[simp] private theorem complexLieConj_tmul (z : ℂ) (X : R.lieAlgebra) :
    complexLieConj R (z ⊗ₜ[ℝ] X) = (starRingEnd ℂ z) ⊗ₜ[ℝ] X :=
  rfl

private theorem complexLieConj_involutive : Function.Involutive (complexLieConj R) := by
  intro X
  induction X using TensorProduct.inductionOn with
  | tmul z X => simp
  | add X Y hX hY => simp [hX, hY]

private theorem complexLieConj_smul (z : ℂ) (X : R.complexLieAlgebra) :
    complexLieConj R (z • X) = starRingEnd ℂ z • complexLieConj R X := by
  induction X using TensorProduct.inductionOn with
  | tmul a X => simp [TensorProduct.smul_tmul', smul_eq_mul]
  | add X Y hX hY => simp [smul_add, hX, hY]

private theorem complexLieConj_lie (X : R.lieAlgebra) (Y : R.complexLieAlgebra) :
    complexLieConj R ⁅(1 : ℂ) ⊗ₜ[ℝ] X, Y⁆ = ⁅(1 : ℂ) ⊗ₜ[ℝ] X, complexLieConj R Y⁆ := by
  induction Y using TensorProduct.inductionOn with
  | tmul z Y => simp [LieAlgebra.ExtendScalars.bracket_tmul]
  | add Y Z hY hZ =>
    let Xc : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] X
    change complexLieConj R ⁅Xc, Y + Z⁆ = ⁅Xc, complexLieConj R (Y + Z)⁆
    rw [LieRing.lie_add Xc Y Z, map_add, hY, hZ, map_add (complexLieConj R) Y Z,
      LieRing.lie_add Xc]

private theorem complexLieConj_complexAdjoint (g : G) (X : R.complexLieAlgebra) :
    complexLieConj R (R.complexAdjoint g X) = R.complexAdjoint g (complexLieConj R X) := by
  induction X using TensorProduct.inductionOn with
  | tmul z X => simp [R.complexAdjoint_tmul]
  | add X Y hX hY => simp [hX, hY]

/-- Conjugate the values of a real-linear root functional. -/
def conjugateCartanRoot (α : 𝔥 →ₗ[ℝ] ℂ) : 𝔥 →ₗ[ℝ] ℂ :=
  (Complex.conjAe.toLinearMap).comp α

@[simp] theorem conjugateCartanRoot_apply (α : 𝔥 →ₗ[ℝ] ℂ) (Y : 𝔥) :
    conjugateCartanRoot α Y = starRingEnd ℂ (α Y) :=
  rfl

@[simp] theorem conjugateCartanRoot_conjugate (α : 𝔥 →ₗ[ℝ] ℂ) :
    conjugateCartanRoot (conjugateCartanRoot α) = α := by
  ext Y
  simp

private theorem complexLieConj_mem_cartanRootSpace {X : R.complexLieAlgebra}
    (hX : X ∈ R.cartanRootSpace 𝔥 α) :
    complexLieConj R X ∈ R.cartanRootSpace 𝔥 (conjugateCartanRoot α) := by
  rw [mem_cartanRootSpace] at hX ⊢
  intro Y
  simpa only [complexLieConj_lie, complexLieConj_smul, conjugateCartanRoot_apply] using
    congrArg (complexLieConj R) (hX Y)

/-- Complex conjugation takes roots to roots. -/
theorem isCartanRoot_conjugate (hα : R.IsCartanRoot 𝔥 α) :
    R.IsCartanRoot 𝔥 (conjugateCartanRoot α) := by
  refine ⟨fun h => hα.1 ?_, ?_⟩
  · ext Y
    have h' := LinearMap.congr_fun h Y
    simpa using h'
  · obtain ⟨X, hX, hX0⟩ := (R.cartanRootSpace 𝔥 α).ne_bot_iff.mp hα.2
    refine (R.cartanRootSpace 𝔥 (conjugateCartanRoot α)).ne_bot_iff.mpr
      ⟨complexLieConj R X, complexLieConj_mem_cartanRootSpace hX, ?_⟩
    exact fun h => hX0 (complexLieConj_involutive.injective (h.trans (map_zero _).symm))

/-- The conjugate root character is the complex conjugate of the original character. -/
theorem cartanRootCharacter_conjugate (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hα : R.IsCartanRoot 𝔥 α) (h : R.cartanSubgroup 𝔥) :
    (R.cartanRootCharacter 𝔥 (conjugateCartanRoot α) h : ℂ) =
      starRingEnd ℂ (R.cartanRootCharacter 𝔥 α h : ℂ) := by
  obtain ⟨X, hX, hX0⟩ := (R.cartanRootSpace 𝔥 α).ne_bot_iff.mp hα.2
  have hCX0 : complexLieConj R X ≠ 0 :=
    fun h => hX0 (complexLieConj_involutive.injective (h.trans (map_zero _).symm))
  apply smul_left_injective ℂ hCX0
  dsimp only
  rw [← complexAdjoint_eq_rootCharacter_smul h𝔥 (isCartanRoot_conjugate hα) h
    (complexLieConj_mem_cartanRootSpace hX), ← complexLieConj_complexAdjoint,
    complexAdjoint_eq_rootCharacter_smul h𝔥 hα h hX, complexLieConj_smul]

/-- An imaginary root character has modulus one on the Cartan subgroup. -/
theorem norm_cartanRootCharacter_of_imaginary (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hα : R.IsImaginaryCartanRoot 𝔥 α) (h : R.cartanSubgroup 𝔥) :
    ‖(R.cartanRootCharacter 𝔥 α h : ℂ)‖ = 1 := by
  have hneg : conjugateCartanRoot α = -α := by
    ext Y
    apply Complex.ext <;> simp [hα.2 Y]
  have hconj := cartanRootCharacter_conjugate h𝔥 hα.1 h
  rw [hneg, cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan h𝔥),
    Units.val_inv_eq_inv_val] at hconj
  let c : ℂ := R.cartanRootCharacter 𝔥 α h
  have hn : ‖c‖⁻¹ = ‖c‖ := by
    simpa only [norm_inv, Complex.norm_conj] using congrArg norm hconj
  have hmul := inv_mul_cancel₀ (norm_ne_zero_iff.mpr (Units.ne_zero (R.cartanRootCharacter 𝔥 α h)))
  change ‖c‖⁻¹ * ‖c‖ = 1 at hmul
  rw [hn] at hmul
  nlinarith [norm_nonneg c]

end Langlands.RealReductive.RealReductiveGroup
