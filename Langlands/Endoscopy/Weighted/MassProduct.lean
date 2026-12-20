import Langlands.Endoscopy.Weighted.PolynomialMass

/-! # Products of adjacent chamber factors in different measure coordinates -/

noncomputable section
open Classical Filter Topology MeasureTheory
open scoped ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified

universe t u v w

variable {B : Type t} {Q : Type u} [MeasurableSpace Q] {Z : Type v} [MeasurableSpace Z]

/-- The joint measure retains an orbit point and its coordinates. Its two
marginals need not be finite. -/
def Joint (ν : Measure Q) (μ : Measure Z) (π : Measure (Q × Z)) : Prop :=
  MeasurePreserving Prod.fst π ν ∧ MeasurePreserving Prod.snd π μ

/-- On the region of interest a factor can be evaluated in a chart where
it converges almost everywhere to a strictly positive finite value. -/
def InChart (l : Filter B) (ν : B → Measure Q) (D : B → Set Q) (r : B → Q → ℝ) : Prop :=
  ∃ (Y : Type w) (_ : MeasurableSpace Y) (μ : Measure Y) (L : Set Y) (h : B → Y → ℝ),
    MeasurableSet L ∧ μ L ≠ ∞ ∧ (∀ b, Measurable (h b)) ∧
    (∀ᵐ y ∂μ.restrict L, ∃ c : ℝ, 0 < c ∧ Tendsto (fun b => h b y) l (𝓝 c)) ∧
    ∀ᶠ b in l, ∃ π : Measure (Q × Y), Joint (ν b) μ π ∧
      ∀ᵐ p ∂π, p.1 ∈ D b → p.2 ∈ L ∧ r b p.1 = h b p.2

/-- The reference chart has a fixed set of positive finite measure mapping
into `D`. Its joint measure also compares the full product with `W`. -/
def ProductChart (l : Filter B) (ν : B → Measure Q) (D : B → Set Q) (μ : Measure Z)
    (K : Set Z) (W : B → Z → ℝ) (g : B → Q → ℝ) : Prop :=
  ∃ E ⊆ K, MeasurableSet E ∧ 0 < μ E ∧ μ E ≠ ∞ ∧
    ∀ᶠ b in l, ∃ π : Measure (Q × Z), Joint (ν b) μ π ∧
      ∀ᵐ p ∂π, p.2 ∈ E → p.1 ∈ D b ∧ W b p.2 = g b p.1

/-- The bounds can be chosen independently of the orbit parameter, after
discarding a set of arbitrarily small orbital measure. -/
def FactorMassStatement : Prop :=
  ∀ (B : Type t) (l : Filter B) [l.IsCountablyGenerated] (Q : Type u) [MeasurableSpace Q]
    (ν : B → Measure Q) (D : B → Set Q), (∀ b, MeasurableSet (D b)) →
    ∀ (r : B → Q → ℝ), (∀ b, Measurable (r b)) → InChart.{t,u,w} l ν D r →
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ c M : ℝ, 0 < c ∧ c ≤ M ∧
      ∀ᶠ b in l, ν b {x | x ∈ D b ∧ r b x ∉ Set.Icc c M} < ε

/-- The different joint measures are related only through their first
marginals. The empty product is allowed. -/
def ProductMassStatement : Prop :=
  ∀ (B : Type t) (l : Filter B) [l.IsCountablyGenerated] (Q : Type u) [MeasurableSpace Q]
    (ν : B → Measure Q) (D : B → Set Q), (∀ b, MeasurableSet (D b)) →
    ∀ (J : Type) [Fintype J] (r : J → B → Q → ℝ), (∀ j b, Measurable (r j b)) →
    (∀ j, InChart.{t,u,w} l ν D (r j)) →
    ∀ (Z : Type v) [MeasurableSpace Z] (μ : Measure Z) (K : Set Z) (W : B → Z → ℝ),
    ProductChart l ν D μ K W (fun b x => ∏ j, r j b x) → PositiveMass l μ K W

def MassProductStatement : Prop :=
  FactorMassStatement.{t,u,w} ∧ ProductMassStatement.{t,u,v,w}

end Langlands.Endoscopy.Weighted.Unramified
