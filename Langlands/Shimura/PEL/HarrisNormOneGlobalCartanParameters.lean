import Langlands.Shimura.PEL.HarrisNormOneCartanCoordinateExpansion
import Langlands.Shimura.PEL.HarrisNormOneGroupChart
import Langlands.Shimura.PEL.HarrisNormOneRegularCartanDiagonalization
import Langlands.Shimura.Unitary.HarrisUnitaryLieModel
import Batteries.Tactic.OpenPrivate

/-! # Affine parameters on global norm-one Cartans -/

noncomputable section

open Algebra MeasureTheory NumberField NormedSpace
open Langlands.Analysis.PolyExpLimit Langlands.Archimedean Langlands.Geometry.Manifold
open scoped BigOperators Classical ContDiff Manifold Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → F →+* ℂ} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "Gᵣ" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "I" => E →+* ℝ
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "𝔧" => normOneMatrixLie D C
local notation "I₁" => 𝓘(ℝ, ↥𝔧)
local notation "S(" a ")" => (conjugationDifference I₁ a).ker
local notation "η(" a ")" => subspaceParameterProduct I₁ (G := G₁) S(a)
local notation "ρ" => normOneMatrixRealization D C
local notation "δ" => normOneConjugatedMatrixRealization D C

private local instance : TopologicalSpace M :=
  (inferInstance : PseudoMetricSpace M).toUniformSpace.toTopologicalSpace
private local instance : T2Space G₁ := by
  let : Module.Finite ℚ A := D.finite_rat
  exact t2Space_normOne σ
private local instance : ChartedSpace ↥𝔧 G₁ := normOneChartedSpace D C
private local instance : LieGroup I₁ ∞ G₁ := normOneLieGroup D C
private local instance : LieGroup I₁ (minSmoothness ℝ 3) G₁ :=
  LieGroup.of_le (n := ∞) (by simp)
private local instance : CompleteSpace ↥𝔧 := FiniteDimensional.complete ℝ _

open private slice_commute from Langlands.Shimura.PEL.HarrisNormOneCartanRadialSlice

/-- The exponential of the real norm-one Lie algebra in matrix coordinates. -/
def harrisNormOneMatrixExponential (X : 𝔧) : G₁ :=
  (normOneMatrixEquiv D C).symm ((normOneMatrixExp D C).expG X)

local notation "exp₁" => harrisNormOneMatrixExponential D C

@[simp]
theorem normOneMatrixRealization_exponential (X : 𝔧) :
    ρ (exp₁ X) = exp (X : M) := by
  change ((normOneMatrixEquiv D C) ((normOneMatrixEquiv D C).symm
    ((normOneMatrixExp D C).expG X)) : Mˣ).val = _
  rw [ContinuousMulEquiv.apply_symm_apply]
  rfl

/-- The multiplier-one chart and the descended matrix group have the same real Lie model. -/
def harrisNormOneUnitaryLieInclusion :
    HarrisUnitaryLieModel n I C.distinguished →ₗ[ℝ] 𝔧 :=
  (HarrisUnitaryLieModel n I C.distinguished).subtype.codRestrict 𝔧 fun X =>
    (mem_normOneMatrixLie_iff D C).mpr (mem_harrisUnitaryLieModel_iff.mp X.property)

/-- The descended exponential agrees with the inverse multiplier-one chart. -/
theorem harrisNormOneMatrixExponential_unitaryChart
    (X : HarrisUnitaryLieModel n I C.distinguished) :
    exp₁ (harrisNormOneUnitaryLieInclusion D C X) =
      ((D.harrisNormOneGroupChart C).symm (harrisUnitaryExp n I C.distinguished X)).val := by
  apply (isClosedEmbedding_normOneMatrixUnit D C).injective
  apply Units.ext
  change ρ (exp₁ (harrisNormOneUnitaryLieInclusion D C X)) = _
  rw [normOneMatrixRealization_exponential]
  let g := (D.harrisNormOneGroupChart C).symm (harrisUnitaryExp n I C.distinguished X)
  change exp (X : M) = pointMatrices D C g.val.val
  calc
    _ = harrisUnitaryMatrix (harrisUnitaryExp n I C.distinguished X) :=
      (harrisUnitaryMatrix_exp X).symm
    _ = harrisUnitaryMatrix (D.harrisNormOneGroupChart C g) := by
      rw [ContinuousMulEquiv.apply_symm_apply]
    _ = _ := rfl

private theorem mem_slice_of_commute (a : G₁) (X : 𝔧) (hX : Commute (ρ a) (X : M)) :
    X ∈ S(a) := by
  let B : ↥𝔧 →ₗ[ℝ] ↥𝔧 := (groupTangentConjugation I₁ a⁻¹).toLinearMap
  have hfix : B X = X := by
    apply (𝔧).subtype_injective
    change (𝔧).subtype (groupTangentConjugation I₁ a⁻¹ X) = (𝔧).subtype X
    have h : (𝔧).subtype X * ρ a = ρ a * (𝔧).subtype X := hX.eq.symm
    rw [coe_normOneTangent_conjugation D C a⁻¹ X, inv_inv, mul_assoc, h,
      ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  let B₀ : ↥𝔧 →ₗ[ℝ] ↥𝔧 := B - LinearMap.id
  apply LinearMap.mem_ker.mpr
  change B₀ X = 0
  have h : B₀ X = B X - X := rfl
  rw [h, hfix, sub_self]

/-- A translated family of commuting matrix exponentials lies in the affine
centralizer slice through any regular point of the family. -/
def HarrisNormOneGlobalCartanParametersStatement : Prop :=
  ∀ (m : ℕ) (X : (Fin m → ℝ) →ₗ[ℝ] 𝔧) (b : G₁) (x₀ : Fin m → ℝ),
    (∀ x y, Commute (X x : M) (X y : M)) → (∀ x, Commute (ρ b) (X x : M)) →
    let τ (x : Fin m → ℝ) := b * exp₁ (X x)
    let a := τ x₀
    IsRegularSemisimple D C a.val →
    ∃ (s : Mˣ) (c : I → Fin n → ℂ) (L : (Fin m → ℝ) →ₗ[ℝ] S(a)),
      (δ s a = fun v => Matrix.diagonal (c v)) ∧ (∀ v, Function.Injective (c v)) ∧
      (∀ x, τ x = a * η(a) (L (x - x₀)))

theorem harrisNormOneGlobalCartanParameters :
    HarrisNormOneGlobalCartanParametersStatement D C := by
  intro m X b x₀ hX hb τ a ha
  obtain ⟨s, c, hs, hc⟩ := harrisNormOneRegularCartanDiagonalization D C a ha
  have hmem (x : Fin m → ℝ) : X x ∈ S(a) := by
    apply mem_slice_of_commute D C
    change Commute (ρ (b * exp₁ (X x₀))) (X x : M)
    rw [map_mul, normOneMatrixRealization_exponential]
    exact (hb x).mul_left ((hX x₀ x).exp_left)
  let L := X.codRestrict S(a) hmem
  refine ⟨s, c, L, hs, hc, fun x => ?_⟩
  apply (isClosedEmbedding_normOneMatrixUnit D C).injective
  apply Units.ext
  change ρ (b * exp₁ (X x)) = ρ ((b * exp₁ (X x₀)) * η(a) (L (x - x₀)))
  rw [map_mul, map_mul, map_mul, normOneMatrixRealization_exponential,
    normOneMatrixRealization_exponential, harrisNormOneCommutingSliceExponential D C S(a)
      (slice_commute D C a s c hs hc), mul_assoc]
  change ρ b * exp (X x : M) = ρ b * (exp (X x₀ : M) * exp (X (x - x₀) : M))
  rw [← exp_add_of_commute (hX x₀ (x - x₀)), ← Submodule.coe_add, ← map_add,
    add_comm x₀, sub_add_cancel]

/-- On every open preconnected regular domain of a commuting exponential
family, the discriminant-normalized character has a coordinate expansion with
root families fixed for the whole family. -/
def HarrisNormOneGlobalCartanExpansionStatement : Prop :=
  ∀ (χ : Subgroup.center Gᵣ →* ℂˣ) (μ : Measure (normOne D.rationalInvolution)),
    μ.IsHaarMeasure →
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (Θ : Gᵣ → ℂ),
    P.IsTempered μ → HasCentralCharacter σ P.linearAction χ⁻¹ →
    P.IsRegularCharacterFunction μ χ Θ →
  ∀ (m : ℕ) (X : (Fin m → ℝ) →ₗ[ℝ] 𝔧) (b : G₁) (x₀ : Fin m → ℝ),
    (∀ x y, Commute (X x : M) (X y : M)) → (∀ x, Commute (ρ b) (X x : M)) →
    let τ (x : Fin m → ℝ) := b * exp₁ (X x)
    let a := τ x₀
    IsRegularSemisimple D C a.val →
    ∃ (s : Mˣ) (c : I → Fin n → ℂ) (L : (Fin m → ℝ) →ₗ[ℝ] S(a))
      (N : Fin m → ℕ) (r : Fin m → ℕ → ℂ),
      (δ s a = fun v => Matrix.diagonal (c v)) ∧ (∀ v, Function.Injective (c v)) ∧
      (∀ x, τ x = a * η(a) (L (x - x₀))) ∧
      ∀ U : Set (Fin m → ℝ), IsOpen U → IsPreconnected U →
        (∀ x ∈ U, IsRegularSemisimple D C (τ x).val) →
        ∃ d : (∀ i, Fin (N i)) → ℂ, U.EqOn
          (fun x => harrisNormOneCartanCharacterProfile D C Θ a s c (L (x - x₀)))
          (fun x => ∑ v, d v * ∏ i, mono (r i) (v i) (x i))

theorem harrisNormOneGlobalCartanExpansion :
    HarrisNormOneGlobalCartanExpansionStatement.{u,v,w,h} D C := by
  intro χ μ hμ P Θ hP hPχ hΘ m X b x₀ hX hb τ a ha
  obtain ⟨s, c, L, hs, hc, hτ⟩ := harrisNormOneGlobalCartanParameters D C m X b x₀ hX hb ha
  obtain ⟨N, r, h⟩ := harrisNormOneCartanCoordinateExpansion D C χ μ hμ P Θ hP hPχ hΘ
    a s c hs hc m (-(L x₀)) L
  have hL (x : Fin m → ℝ) : -(L x₀) + L x = L (x - x₀) := by
    rw [map_sub, sub_eq_add_neg, add_comm]
  refine ⟨s, c, L, N, r, hs, hc, hτ, fun U hU hUconn hreg => ?_⟩
  obtain ⟨d, hd⟩ := h U hU hUconn fun x hx => by
    rw [hL, ← hτ x]
    exact hreg x hx
  refine ⟨d, fun x hx => ?_⟩
  change harrisNormOneCartanCharacterProfile D C Θ a s c (L (x - x₀)) = _
  rw [← hL x]
  exact hd hx

end Langlands.Shimura.KottwitzReal
