import Langlands.Endoscopy.Weighted.LogGerm
import Langlands.LocalField.CharZeroPadicRealization

/-! # Uniqueness and separation of constants in logarithmic germs -/

noncomputable section
open Filter Topology Langlands.LocalField Langlands.CharZeroLocalField

namespace Langlands.Endoscopy.Weighted.LogGerm

universe u

/-- The sum of the coordinate distances on the split torus. -/
def coordinateRadius {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {I : Type} [Fintype I] (a : Torus F I) : ℝ :=
  ∑ i, residueNormalizedAbsoluteValue F ((a i : F) - 1)

/-- Each root is a nonzero integral combination of a rationally independent
family of simple directions, with coefficients of absolute value at most six. -/
def SmallRootCoordinates {I : Type} (S : Finset (I → ℤ)) : Prop :=
  ∃ (r : ℕ) (Δ : Fin r → I → ℤ),
    LinearIndependent ℚ (fun j i => (Δ j i : ℚ)) ∧
    ∀ α ∈ S, ∃ c : Fin r → ℤ, c ≠ 0 ∧ (∀ j, (c j).natAbs ≤ 6) ∧
      ∀ i, α i = ∑ j, c j * Δ j i

/-- Radial uniqueness on every finite character family. -/
def RadialUniquenessStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I],
    IsRadius (coordinateRadius (F := F) (I := I)) ∧
    ∀ (S : Finset (I → ℤ)) (d : Torus F I → ℝ), IsRadius d →
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝 1, d a ≤ C * coordinateRadius a) →
      UniqueModuloError S d

/-- An arc on which all root logarithms have zero intercept as polynomials
in a common integer. Different roots can have different slopes. -/
def RootArcStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)), 5 < residueChar F → SmallRootCoordinates S →
    ∃ (a : ℕ → Torus F I) (slope : (I → ℤ) → ℝ), Tendsto a atTop (𝓝 1) ∧
      ∀ᶠ k in atTop, ∀ α ∈ S, eval α (a k) ≠ 1 ∧
        Real.log (residueNormalizedAbsoluteValue F
          ((eval α (a k) : F) - (eval α (a k) : F)⁻¹)) = slope α * k

/-- Separation from the positive-length span, with no independence assumption
on the set of logarithmic monomials. -/
def ConstantSeparationStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)), 5 < residueChar F → SmallRootCoordinates S →
    SeparatesConstants F S

/-- Analytic and root-theoretic inputs for extracting an unshifted value. -/
def LogGermRigidityStatement : Prop :=
  RadialUniquenessStatement.{u} ∧ RootArcStatement.{u} ∧ ConstantSeparationStatement.{u}

end Langlands.Endoscopy.Weighted.LogGerm
