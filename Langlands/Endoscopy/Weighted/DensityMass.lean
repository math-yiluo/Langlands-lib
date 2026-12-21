import Langlands.Endoscopy.Weighted.DensityChart

/-! # Transferring a positive mass estimate through a unipotent density -/

noncomputable section
open Classical Filter Topology MeasureTheory Langlands.GroupScheme
open Langlands.Endoscopy.Weighted.LogGerm
open scoped ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified

universe t m v u

attribute [local instance] radicalTop radicalMeasurable

variable {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)} {R : RadicalOrbit F S}
  {Z : Type v} [MeasurableSpace Z]

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : MeasurableSpace F := borel F

namespace DensityData
variable (A : DensityData.{t,m} R)

/-- The region in the reference parabolic is chosen for the mass estimate.
It may be smaller than the region required for the test. -/
structure Reference (ρ : Measure Z) where
  f : A.Y × A.X × RationalPoint.unipotent R.χ → Z
  measure : MeasurePreserving f (A.dy.prod (A.ν.prod A.du)) ρ
  L : Set Z
  measurable : MeasurableSet L
  positive : 0 < ρ L
  finite : ρ L ≠ ∞
  inside : ∀ᵐ p ∂A.dy.prod (A.ν.prod A.du), f p ∈ L →
    p.2.1 ∈ A.T ∧ ∀ z ∈ A.K, A.e ((p.2.1,z),p.2.2) ∈ A.W

variable {A} {ρ : Measure Z} (J : A.Reference ρ)

/-- Agreement of real functions, tested only over the reference region. -/
def Reference.Matches (g : Z → ℝ) (h : (A.idx → F) → ℝ) : Prop :=
  ∀ᵐ p ∂A.dy.prod (A.ν.prod A.du), J.f p ∈ J.L →
    ∀ z ∈ A.K, g (J.f p) = h (A.e ((p.2.1,z),p.2.2))

end DensityData

/-- The bound compares the entire distribution on the selected region. -/
def DensityComparisonStatement : Prop :=
  ∀ {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)} {R : RadicalOrbit F S}
    {A : DensityData.{t,m} R} {Z : Type v} [MeasurableSpace Z] {ρ : Measure Z}
    (J : A.Reference ρ) (g : Z → ℝ) (h : (A.idx → F) → ℝ),
    Measurable g → Measurable h → J.Matches g h → ∀ E : Set ℝ, MeasurableSet E →
      ρ {x | x ∈ J.L ∧ g x ∈ E} ≤ A.dy Set.univ * A.dz {x | x ∈ A.W ∧ h x ∈ E}

/-- Uniformly positive mass with two bounds survives the change of measure. -/
def DensityPositiveStatement : Prop :=
  ∀ {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)} {R : RadicalOrbit F S}
    {A : DensityData.{t,m} R} {Z : Type v} [MeasurableSpace Z] {ρ : Measure Z}
    (J : A.Reference ρ) {B : Type u} (l : Filter B) (g : B → Z → ℝ) (h : B → (A.idx → F) → ℝ),
    (∀ b, Measurable (g b)) → (∀ b, Measurable (h b)) → (∀ᶠ b in l, J.Matches (g b) (h b)) →
    PositiveMass l ρ J.L g → PositiveMass l A.dz A.W h

def DensityMassStatement : Prop :=
  DensityComparisonStatement.{t,m,v} ∧ DensityPositiveStatement.{t,m,v,u}

end Langlands.Endoscopy.Weighted.Unramified
