import Langlands.Representation.Archimedean.MatrixTensorHilbert
import Langlands.Shimura.PEL.HarrisKottwitzMatrixMultiplicityLie

/-! # The product Hilbert realization of the signature unitary group -/

noncomputable section

open Langlands.Archimedean
open scoped BigOperators InnerProductSpace Matrix

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 60000

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.Shimura.KottwitzReal

universe u h

variable (n : ℕ) {I : Type u} [DecidableEq I] (d : I)

local notation "U" => ↥(HarrisUnitaryGroup n I d)
local notation "U₁" => ↥(HarrisUnitaryGroup n Unit ())
local notation "K" => harrisUnitaryCompact n I d
local notation "K₁" => harrisUnitaryCompact n Unit ()
local notation "J" => harrisMatrixCompactComplement n d
local notation "inc" => (harrisFactorInclusion n d : U₁ →* U)
local notation "e" => harrisMatrixUnitaryProductEquiv n d

theorem harrisMatrixUnitaryProductEquiv_symm_inclusion (a : U₁) : (e).symm (inc a) = (a, 1) := by
  rw [ContinuousMulEquiv.symm_apply_eq]
  change inc a = inc a * ((1 : J) : U)
  rw [OneMemClass.coe_one, mul_one]

theorem harrisMatrixUnitaryProductEquiv_symm_complement (c : J) : (e).symm (c : U) = (1, c) := by
  rw [ContinuousMulEquiv.symm_apply_eq]
  change (c : U) = inc 1 * (c : U)
  rw [map_one, one_mul]

theorem harrisMatrixUnitaryProductEquiv_symm_fst_mem (k : U) (hk : k ∈ K) :
    ((e).symm k).1 ∈ K₁ := by
  obtain ⟨a, ha, c, hc, rfl⟩ := harrisMatrixUnitaryProduct_factors n d k hk
  have : inc a * c = (e) (a, ⟨c, hc⟩) := rfl
  rw [this, ContinuousMulEquiv.symm_apply_apply]
  exact ha

variable (R : HarrisMatrixRealRepresentation.{0,h} n Unit ()) {m : ℕ}
  (τ : harrisMatrixCompactComplement n d →* Matrix (Fin m) (Fin m) ℂ)

local notation "H" => PiLp 2 (fun _ : Fin m => R.Space)

/-- The action of the signature unitary group on `m` orthogonal copies of a
distinguished realization: `inc a * c` acts by `τ(c) ⊗ R(a)`. -/
def harrisMatrixProductAction : U →* (H →L[ℂ] H) :=
  (matrixTensorRepresentation R.action τ).comp (e).symm.toMulEquiv.toMonoidHom

theorem harrisMatrixProductAction_eq (g : U) :
    harrisMatrixProductAction n d R τ g = matrixTensorRepresentation R.action τ ((e).symm g) :=
  rfl

theorem harrisMatrixProductAction_apply (g : U) (x : H) (i : Fin m) :
    harrisMatrixProductAction n d R τ g x i =
      ∑ l, τ ((e).symm g).2 i l • R.action ((e).symm g).1 (x l) :=
  matrixTensorRepresentation_apply _ _ _ _ _

theorem harrisMatrixProductAction_inclusion (a : U₁) (x : H) (i : Fin m) :
    harrisMatrixProductAction n d R τ (inc a) x i = R.action a (x i) := by
  rw [harrisMatrixProductAction_apply, harrisMatrixUnitaryProductEquiv_symm_inclusion]
  simp [Matrix.one_apply]

theorem harrisMatrixProductAction_complement (c : J) (x : H) (i : Fin m) :
    harrisMatrixProductAction n d R τ (c : U) x i = ∑ l, τ c i l • x l := by
  rw [harrisMatrixProductAction_apply, harrisMatrixUnitaryProductEquiv_symm_complement]
  simp

theorem isContinuousRepresentation_harrisMatrixProduct (hτ : Continuous τ) :
    IsContinuousRepresentation (harrisMatrixProductAction n d R τ) := by
  have h := isContinuousRepresentation_matrixTensor R.continuous_action hτ
  unfold IsContinuousRepresentation at h ⊢
  have hc : Continuous fun q : U × H => ((e).symm q.1, q.2) :=
    ((e).symm.continuous.comp continuous_fst).prodMk continuous_snd
  have heq : (fun q : U × H => harrisMatrixProductAction n d R τ q.1 q.2) =
      (fun p : (U₁ × J) × H => matrixTensorRepresentation R.action τ p.1 p.2) ∘
        fun q : U × H => ((e).symm q.1, q.2) := by
    funext q
    rw [harrisMatrixProductAction_eq]
    rfl
  rw [heq]
  exact h.comp hc

theorem inner_harrisMatrixProductAction
    (hR : ∀ (a : U₁) (v w : R.Space), ⟪R.action a v, R.action a w⟫_ℂ = ⟪v, w⟫_ℂ)
    (hτu : ∀ c, τ c ∈ Matrix.unitaryGroup (Fin m) ℂ) (g : U) (x y : H) :
    ⟪harrisMatrixProductAction n d R τ g x, harrisMatrixProductAction n d R τ g y⟫_ℂ =
      ⟪x, y⟫_ℂ :=
  inner_matrixTensorRepresentation R.action τ hR hτu _ x y

theorem isTopologicallyIrreducible_harrisMatrixProduct (hm : 0 < m)
    (hτi : ∀ W : Submodule ℂ (Fin m → ℂ), (∀ c, ∀ v ∈ W, τ c *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    IsTopologicallyIrreducible (harrisMatrixProductAction n d R τ) := by
  have h := isTopologicallyIrreducible_matrixTensor (π := R.action) hm R.irreducible hτi
  refine ⟨h.1, fun W hW hinv => h.2 W hW fun p w hw => ?_⟩
  have := hinv ((e) p) w hw
  change matrixTensorRepresentation R.action τ ((e).symm ((e) p)) w ∈ W at this
  rwa [ContinuousMulEquiv.symm_apply_apply] at this

/-- A vector of the product realization is finite for the compact subgroup exactly when
each coordinate is finite for the compact subgroup of the distinguished factor. -/
theorem isFiniteVector_harrisMatrixProduct_iff (x : H) :
    FiniteVectors.IsFiniteVector
        (harrisMatrixCompactAction n I d (harrisMatrixProductAction n d R τ)) x ↔
      ∀ i, FiniteVectors.IsFiniteVector (harrisMatrixCompactAction n Unit () R.action) (x i) :=
  isFiniteVector_matrixTensor_iff (π := R.action) (τ := τ) _ _
    ((e).symm.toMulEquiv.toMonoidHom.comp (K).subtype) (K₁).subtype
    (harrisMatrixCompactFactorInclusion n d) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun k => ⟨⟨_, harrisMatrixUnitaryProductEquiv_symm_fst_mem n d k.val k.property⟩, rfl⟩)
    (fun a => harrisMatrixUnitaryProductEquiv_symm_inclusion n d a.val) x

/-- Admissibility of the product realization for the compact subgroup. -/
theorem isAdmissible_harrisMatrixProduct :
    IsAdmissibleGKModule (harrisMatrixCompactAction n I d (harrisMatrixProductAction n d R τ)) :=
  isAdmissibleGKModule_of_coordinates (harrisMatrixCompactFactorInclusion n d)
    (continuous_harrisMatrixCompactFactorInclusion n d)
    (fun i : Fin m => (PiLp.proj 2 (fun _ : Fin m => R.Space) i : H →L[ℂ] R.Space).toLinearMap)
    (fun i a x => by
      change harrisMatrixProductAction n d R τ (inc a.val) x i = R.action a.val (x i)
      exact harrisMatrixProductAction_inclusion n d R τ a.val x i)
    (fun x hx => by
      ext i
      exact hx i)
    R.admissible

/-- The product realization `τ ⊗ R` of the signature unitary group is a continuous
representation when `τ` is continuous, unitary when `R` and `τ` are, topologically irreducible
when `τ` is irreducible of positive degree, and admissible for the compact subgroup; its
compact-finite vectors are exactly the tuples of compact-finite vectors of `R`. -/
def HarrisMatrixProductHilbertStatement : Prop :=
  (Continuous τ → IsContinuousRepresentation (harrisMatrixProductAction n d R τ)) ∧
  ((∀ (a : U₁) (v w : R.Space), ⟪R.action a v, R.action a w⟫_ℂ = ⟪v, w⟫_ℂ) →
    (∀ c, τ c ∈ Matrix.unitaryGroup (Fin m) ℂ) → ∀ (g : U) (x y : H),
      ⟪harrisMatrixProductAction n d R τ g x, harrisMatrixProductAction n d R τ g y⟫_ℂ =
        ⟪x, y⟫_ℂ) ∧
  (0 < m → (∀ W : Submodule ℂ (Fin m → ℂ), (∀ c, ∀ v ∈ W, τ c *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    IsTopologicallyIrreducible (harrisMatrixProductAction n d R τ)) ∧
  (∀ x : H, FiniteVectors.IsFiniteVector
      (harrisMatrixCompactAction n I d (harrisMatrixProductAction n d R τ)) x ↔
    ∀ i, FiniteVectors.IsFiniteVector (harrisMatrixCompactAction n Unit () R.action) (x i)) ∧
  IsAdmissibleGKModule (harrisMatrixCompactAction n I d (harrisMatrixProductAction n d R τ))

theorem harrisMatrixProductHilbert_statement : HarrisMatrixProductHilbertStatement n d R τ :=
  ⟨isContinuousRepresentation_harrisMatrixProduct n d R τ,
    fun hR hτu => inner_harrisMatrixProductAction n d R τ hR hτu,
    fun hm hτi => isTopologicallyIrreducible_harrisMatrixProduct n d R τ hm hτi,
    isFiniteVector_harrisMatrixProduct_iff n d R τ,
    isAdmissible_harrisMatrixProduct n d R τ⟩

end Langlands.Shimura.KottwitzReal
