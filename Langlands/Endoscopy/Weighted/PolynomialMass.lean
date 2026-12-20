import Langlands.Endoscopy.Weighted.ExtremalHeights

/-! # Bounds for corrected vectors from a set of positive measure -/

noncomputable section
open Classical Filter Topology MeasureTheory
open Langlands.Endoscopy.Weighted.LogGerm
open scoped ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified
open TorusCancellation

universe t m e v u

/-- On a fixed compact part of the coordinate space, a subset of uniformly
positive measure sees the norm in one fixed interval. The subset may vary. -/
def PositiveMass {B : Type v} {X : Type u} [MeasurableSpace X] (l : Filter B)
    (μ : Measure X) (K : Set X) (W : B → X → ℝ) : Prop :=
  ∃ (δ : ℝ≥0∞) (c M : ℝ), 0 < δ ∧ 0 < c ∧ c ≤ M ∧
    ∀ᶠ b in l, δ ≤ μ {x | x ∈ K ∧ c ≤ W b x ∧ W b x ≤ M}

/-- An upper bound on a subset controls evaluation at any given point,
independently of the subset and the coefficients. -/
def PolynomialValueBoundStatement : Prop :=
  ∀ (F : Type t) [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
    [MeasurableSpace F] [BorelSpace F] (ι : Type) [Fintype ι]
    (μ : Measure (ι → F)) [μ.IsAddHaarMeasure] (K : Set (ι → F)), IsCompact K →
    ∀ (D : ℕ) (δ : ℝ≥0∞), 0 < δ → ∀ M : ℝ, 0 < M → ∀ y : ι → F,
    ∃ B : ℝ, 0 < B ∧ ∀ p : MvPolynomial ι F, p.totalDegree ≤ D →
      δ ≤ μ {z | z ∈ K ∧ ‖MvPolynomial.eval z p‖ ≤ M} → ‖MvPolynomial.eval y p‖ ≤ B

/-- On the dense locus where the denominator is nonzero, the two-sided
measure estimate supplies pointwise upper bounds and one lower witness. -/
def RationalMassStatement : Prop :=
  ∀ (F : Type t) [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
    [MeasurableSpace F] [BorelSpace F] (I ι κ J : Type)
    [Fintype I] [Fintype ι] [Fintype κ] [Fintype J]
    (μ : Measure (ι → F)) [μ.IsAddHaarMeasure] (K : Set (ι → F)), IsCompact K →
    ∀ (D : ℕ) (α : J → I → ℤ), (∀ j, Primitive (α j)) →
    ∀ (T : Set (Torus F I)), Dense T → (∀ b ∈ T, walls α b ≠ 0) →
    ∀ (u : Torus F I → F), ContinuousAt u 1 → u 1 ≠ 0 →
    ∀ (f : κ → Torus F I → (ι → F) → F), (∀ k, f k ∈ space F I ι D) →
    ∀ (W : Torus F I → (ι → F) → ℝ),
    (∀ᶠ b in 𝓝[T] 1, ∀ z, ‖fun k => f k b z‖ = ‖u b * walls α b‖ * W b z) →
    PositiveMass (𝓝[T] 1) μ K W →
      (∀ y, ∃ B : ℝ, ∀ᶠ b in 𝓝[T] 1, W b y ≤ B) ∧
      ∃ y ∈ K, ∃ c : ℝ, 0 < c ∧ ∀ᶠ b in 𝓝[T] 1, c ≤ W b y

private local instance {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : MeasurableSpace F := borel F

namespace OrbitChart.ExtremalData

variable {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)} {D : ℕ} {R : RadicalOrbit F S}
  {C : OrbitChart.{t,m} R D} {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Φ : Finset E} {a : Submodule ℝ E} {A : C.LeviData Φ a}

def Mass (V : ExtremalData A) (w : V.Λ → Torus F I → (C.L.ι → F) → V.κ → F) : Prop :=
  ∀ ω, PositiveMass (𝓝[positions F S] 1) C.L.μ C.L.K (fun b z => ‖V.factor ω b • w ω b z‖)

end OrbitChart.ExtremalData

/-- Apply the measure criterion to the corrected extremal vector in each
representation before using the chamber height formula. -/
def OrbitMassStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)), Dense (positions F S) →
    ∀ (R : RadicalOrbit F S) (D : ℕ) (C : OrbitChart.{t,m} R D)
    (E : Type e) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Φ : Finset E) (a : Submodule ℝ E) (A : C.LeviData Φ a) (V : OrbitChart.ExtremalData A)
    (w : V.Λ → Torus F I → (C.L.ι → F) → V.κ → F),
    V.Denominators w → V.Mass w → V.Bounds w

def PolynomialMassStatement : Prop :=
  PolynomialValueBoundStatement.{t} ∧ RationalMassStatement.{t} ∧ OrbitMassStatement.{t,m,e}

end Langlands.Endoscopy.Weighted.Unramified
