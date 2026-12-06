import Langlands.Shimura.PEL.HarrisNormOneStabilizerModular
import Langlands.Shimura.PEL.HarrisRankOneNormOneRealization

/-! # Modular twists on the signed norm-one Harris line stabilizer

The modular character of the signed norm-one isotropic-line stabilizer `P₁`
is `Δ(p) = exp (2 r λ(p))`, with `λ = harrisRealRankOneLogWeight`. Hence an
action of `P₁` on a finite-dimensional inner-product space that scales norms by
`exp (r λ(p))` has squared norms covariant under `Δ`, which is the hypothesis
of the unitary realization of the rank-one compact picture. The basic example
is the normalized twist `p ↦ exp (r λ(p)) ρ(p)` of an isometric action `ρ`.
At imaginary parameters this gives unitary Hilbert realizations of the
compact picture induced from such a twist. -/

set_option autoImplicit false
set_option quotPrecheck false

noncomputable section

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution NumberField ContRepresentation MeasureTheory MeasureTheory.Measure
open Langlands.Archimedean
open scoped _root_.InnerProductSpace

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {r : ℕ}
  (D : CentralSimpleUnitaryData E F A (r + 1))
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ) (hr : 0 < r)

local notation "σ" => D.rationalInvolution
local notation "G₁" => ↥(normOne D.rationalInvolution)
local notation "P₁" => harrisNormOneIsotropicLineStabilizer D C hr
local notation "Kc" => harrisNormOneCompact D C
local notation "ℓ" => harrisRealRankOneLogWeight D C hr

attribute [local instance] AlgebraInvolution.points_t2Space

section Twist

variable {V : Type h} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The normalized modular twist `p ↦ exp (r λ(p)) ρ(p)` of an action of the
signed norm-one line stabilizer. -/
def harrisNormOneModularTwist (ρ : ContRepresentation ℂ P₁ V) : ContRepresentation ℂ P₁ V :=
  coinductionExponentialTwist ρ (harrisNormOneRankOneLog D C hr) fun _ => (r : ℂ)

theorem harrisNormOneModularTwist_apply (ρ : ContRepresentation ℂ P₁ V) (p : P₁) (x : V) :
    harrisNormOneModularTwist D C hr ρ p x =
      ((Real.exp (r * ℓ p.val.val) : ℝ) : ℂ) • ρ p x := by
  rw [harrisNormOneModularTwist, coinductionExponentialTwist_apply, coinductionTwistFactor,
    Fin.sum_univ_one, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_natCast]
  rfl

/-- The twist does not change the action of the compact intersection. -/
theorem harrisNormOneModularTwist_compact (ρ : ContRepresentation ℂ P₁ V)
    (m : (P₁ ⊓ Kc : Subgroup G₁)) :
    harrisNormOneModularTwist D C hr ρ (Subgroup.inclusion inf_le_left m) =
      ρ (Subgroup.inclusion inf_le_left m) := by
  have h := harrisNormOneRankOneLog_eq_one_of_compact D C hr
    (Subgroup.inclusion inf_le_left m) m.property.2
  ext x
  rw [harrisNormOneModularTwist, coinductionExponentialTwist_apply, h, toAdd_one,
    coinductionTwistFactor_zero, one_smul]

theorem continuous_harrisNormOneModularTwist {ρ : ContRepresentation ℂ P₁ V}
    (hρ : Continuous fun x : P₁ × V => ρ x.1 x.2) :
    Continuous fun x : P₁ × V => harrisNormOneModularTwist D C hr ρ x.1 x.2 :=
  continuous_coinductionExponentialTwist ρ (harrisNormOneRankOneLog D C hr) hρ _

/-- The twist of an isometric action scales norms by `exp (r λ(p))`. -/
theorem norm_harrisNormOneModularTwist {ρ : ContRepresentation ℂ P₁ V}
    (hρ : ∀ (p : P₁) (x : V), ‖ρ p x‖ = ‖x‖) (p : P₁) (x : V) :
    ‖harrisNormOneModularTwist D C hr ρ p x‖ = Real.exp (r * ℓ p.val.val) * ‖x‖ := by
  rw [harrisNormOneModularTwist_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), hρ]

end Twist

variable [Module.Finite ℚ A]

private local instance : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
private local instance : LocallyCompactSpace P₁ :=
  (isClosed_harrisNormOneIsotropicLineStabilizer D C hr).locallyCompactSpace
private local instance : SecondCountableTopology G₁ := secondCountableTopology_normOne σ

variable {V : Type h} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- An action of `P₁` scaling norms by `exp (r λ(p))` has squared norms
covariant under the modular character of `P₁`. -/
theorem sq_norm_eq_modularCharacter_of_norm_eq {π : ContRepresentation ℂ P₁ V}
    (hnorm : ∀ (p : P₁) (x : V), ‖π p x‖ = Real.exp (r * ℓ p.val.val) * ‖x‖)
    (p : P₁) (x : V) : ‖π p x‖ ^ 2 = (modularCharacter p : ℝ) * ‖x‖ ^ 2 := by
  rw [hnorm, modularCharacter_harrisNormOneIsotropicLineStabilizer, mul_pow,
    ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

set_option maxHeartbeats 400000 in
/-- If the inducing action scales norms by `exp (r λ(p))`, the rank-one
compact picture has a discrete unitary Hilbert realization at every imaginary
parameter. -/
theorem exists_harrisNormOneRankOneUnitaryRealization_of_norm_eq
    [FiniteDimensional ℂ V] {π : ContRepresentation ℂ P₁ V}
    {τ : ContRepresentation ℂ (P₁ ⊓ Kc : Subgroup G₁) V}
    (hτ : ∀ m : (P₁ ⊓ Kc : Subgroup G₁), τ m = π (Subgroup.inclusion inf_le_left m))
    (hπ : Continuous fun x : P₁ × V => π x.1 x.2) (μ : Measure G₁) [μ.IsHaarMeasure]
    (hnorm : ∀ (p : P₁) (x : V), ‖π p x‖ = Real.exp (r * ℓ p.val.val) * ‖x‖)
    (t : Fin 1 → ℝ) :
    ∃ (H : Type (max w h)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (β : G₁ →* (H →L[ℂ] H))
      (J : τ.coindV (subgroupInclusionHom
        (show (P₁ ⊓ Kc : Subgroup G₁) ≤ Kc from inf_le_right)) →L[ℂ] H),
      IsContinuousRepresentation β ∧
      (∀ g x y, ⟪β g x, β g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
      Function.Injective J ∧ DenseRange J ∧ HasOrthogonalIrreducibleDecomposition β ∧
      ∀ g f, J (harrisNormOneRankOneCompactAction D C hr hτ hπ
        (fun i => (t i : ℂ) * Complex.I) g f) = β g (J f) :=
  exists_harrisNormOneRankOneUnitaryRealization D C hr hτ hπ μ
    (sq_norm_eq_modularCharacter_of_norm_eq D C hr hnorm) t

set_option maxHeartbeats 400000 in
/-- For an isometric action `ρ` of `P₁`, the compact picture induced from its
normalized modular twist has a discrete unitary Hilbert realization at every
imaginary parameter. -/
theorem exists_harrisNormOneModularTwistUnitaryRealization
    [FiniteDimensional ℂ V] {ρ : ContRepresentation ℂ P₁ V}
    {τ : ContRepresentation ℂ (P₁ ⊓ Kc : Subgroup G₁) V}
    (hτ : ∀ m : (P₁ ⊓ Kc : Subgroup G₁), τ m = ρ (Subgroup.inclusion inf_le_left m))
    (hρ : Continuous fun x : P₁ × V => ρ x.1 x.2)
    (hunit : ∀ (p : P₁) (x : V), ‖ρ p x‖ = ‖x‖) (μ : Measure G₁) [μ.IsHaarMeasure]
    (t : Fin 1 → ℝ) :
    ∃ (H : Type (max w h)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (β : G₁ →* (H →L[ℂ] H))
      (J : τ.coindV (subgroupInclusionHom
        (show (P₁ ⊓ Kc : Subgroup G₁) ≤ Kc from inf_le_right)) →L[ℂ] H),
      IsContinuousRepresentation β ∧
      (∀ g x y, ⟪β g x, β g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
      Function.Injective J ∧ DenseRange J ∧ HasOrthogonalIrreducibleDecomposition β ∧
      ∀ g f, J (harrisNormOneRankOneCompactAction D C hr
        (fun m => (hτ m).trans (harrisNormOneModularTwist_compact D C hr ρ m).symm)
        (continuous_harrisNormOneModularTwist D C hr hρ)
        (fun i => (t i : ℂ) * Complex.I) g f) = β g (J f) :=
  exists_harrisNormOneRankOneUnitaryRealization_of_norm_eq D C hr _ _ μ
    (norm_harrisNormOneModularTwist D C hr hunit) t

end Langlands.Shimura.KottwitzReal
