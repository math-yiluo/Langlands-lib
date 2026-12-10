import Langlands.Shimura.PEL.HarrisNormOneSplitLocalComparison
import Batteries.Tactic.OpenPrivate

/-! # Character expansions in a prescribed diagonal Cartan basis -/

noncomputable section

open NumberField Algebra MeasureTheory Matrix Set
open Langlands.Analysis.PolyExpLimit Langlands.Archimedean Langlands.Geometry.Manifold
open scoped Classical ContDiff Manifold Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "Gᵣ" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "I" => E →+* ℝ
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "𝔧" => normOneMatrixLie D C
local notation "I₁" => 𝓘(ℝ, ↥𝔧)
local notation "δ" => normOneConjugatedMatrixRealization D C
local notation "ρ" => normOneMatrixRealization D C
local notation "exp₁" => harrisNormOneMatrixExponential D C
local notation "S(" a ")" => (conjugationDifference I₁ a).ker
local notation "η(" a ")" => subspaceParameterProduct I₁ (G := G₁) S(a)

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

open private conjugated_slice_coordinates from Langlands.Shimura.PEL.HarrisNormOneCartanRadialSlice
open private sqrt_discriminant_of_diagonalization from
  Langlands.Shimura.PEL.HarrisNormOneCartanCoordinateExpansion

theorem norm_diagonal_profile (Θ : Gᵣ → ℂ) (g : G₁) (s : Mˣ) (z : I → Fin n → ℂ)
    (hz : δ s g = fun v => diagonal (z v)) :
    ‖(∏ v, (vandermonde (z v)).det) * Θ g.val‖ =
      Real.sqrt (harrisAbsoluteWeylDiscriminant D C g.val) * ‖Θ g.val‖ := by
  rw [norm_mul, sqrt_discriminant_of_diagonalization D C g s z hz]

/-- In a prescribed diagonal basis, the Vandermonde-weighted character of a
commuting exponential family has a product expansion on each regular chamber. -/
def HarrisNormOneDiagonalCartanExpansionStatement : Prop :=
  ∀ (χ : Subgroup.center Gᵣ →* ℂˣ) (μ : Measure (normOne D.rationalInvolution)),
    μ.IsHaarMeasure →
    ∀ (P : RealRepresentation.{u,v,w,h} D C) (Θ : Gᵣ → ℂ),
    P.IsTempered μ → HasCentralCharacter σ P.linearAction χ⁻¹ →
    P.IsRegularCharacterFunction μ χ Θ →
    ∀ (m : ℕ) (X : (Fin m → ℝ) →ₗ[ℝ] 𝔧) (b : G₁) (s : Mˣ)
      (z : (Fin m → ℝ) → I → Fin n → ℂ),
      (∀ x y, Commute (X x : M) (X y : M)) → (∀ x, Commute (ρ b) (X x : M)) →
      let τ (x : Fin m → ℝ) := b * exp₁ (X x)
      (∀ x, δ s (τ x) = fun v => diagonal (z x v)) →
      ∀ x₀ : Fin m → ℝ, IsRegularSemisimple D C (τ x₀).val →
        ∃ (N : Fin m → ℕ) (r : Fin m → ℕ → ℂ),
          ∀ U : Set (Fin m → ℝ), IsOpen U → IsPreconnected U →
            (∀ x ∈ U, IsRegularSemisimple D C (τ x).val) →
            ∃ d : (∀ i, Fin (N i)) → ℂ, U.EqOn
              (fun x => (∏ v, (vandermonde (z x v)).det) * Θ (τ x).val)
              (fun x => ∑ j, d j * ∏ i, mono (r i) (j i) (x i))

theorem harrisNormOneDiagonalCartanExpansion :
    HarrisNormOneDiagonalCartanExpansionStatement.{u,v,w,h} D C := by
  intro χ μ hμ P Θ hP hχ hΘ m X b s z hX hb τ hz x₀ hreg
  let a := τ x₀
  have ha : δ s a = fun v => diagonal (z x₀ v) := hz x₀
  have hc := (isRegularSemisimple_iff_injective_normOneDiagonal D C a s (z x₀) ha).mp hreg
  obtain ⟨_, _, L, _, _, hτ⟩ := harrisNormOneGlobalCartanParameters D C m X b x₀ hX hb hreg
  obtain ⟨N, r, h⟩ := harrisNormOneCartanCoordinateExpansion D C χ μ hμ P Θ hP hχ hΘ
    a s (z x₀) ha hc m (-(L x₀)) L
  have hL (x : Fin m → ℝ) : -(L x₀) + L x = L (x - x₀) := by
    rw [map_sub, sub_eq_add_neg, add_comm]
  refine ⟨N, r, fun U hU hconn hUreg => ?_⟩
  obtain ⟨d, hd⟩ := h U hU hconn fun x hx => by
    rw [hL, ← hτ x]
    exact hUreg x hx
  refine ⟨d, fun x hx => ?_⟩
  have hp := hd hx
  change harrisNormOneCartanCharacterProfile D C Θ a s (z x₀) (-(L x₀) + L x) = _ at hp
  rw [hL] at hp
  let z' (v : I) (i : Fin n) :=
    matrixSliceCoordinate (matrixSliceWeight (normOneConjugatedLieEquiv D C s) (η(a)) v i)
      (z x₀ v i) (L (x - x₀))
  have hz' : δ s (a * η(a) (L (x - x₀))) = fun v => diagonal (z' v) :=
    conjugated_slice_coordinates D C a s (z x₀) ha hc (L (x - x₀))
  rw [← hτ x, hz x] at hz'
  have he : z' = z x := by
    funext v i
    simpa only [diagonal_apply_eq] using (congrArg (fun Y : M => Y v i i) hz').symm
  change (∏ v, (vandermonde (z' v)).det) * Θ (a * η(a) (L (x - x₀))).val = _ at hp
  rw [he, ← hτ x] at hp
  exact hp

end Langlands.Shimura.KottwitzReal
