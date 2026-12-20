import Langlands.Endoscopy.Weighted.ParabolicComparison

/-! # Comparing adjacent factors over moving parabolic orbits -/

noncomputable section
open MeasureTheory Filter Topology Langlands.QuotientIntegration Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer
open scoped NNReal ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w z t e

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {Y : Type z} [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace M Y}
  {A : Subgroup M} {H : Subgroup G}

variable {T : Type t} {l : Filter T} {a : T → ℝ≥0}

/-- The point in the Levi varies by left translation on its whole orbit,
with translation parameters eventually in a fixed compact set. -/
structure ParabolicMotion (B : TwistedSpace G X) (C : TwistedSpace M Y)
    (A : Subgroup M) (H : Subgroup G) (l : Filter T) (a : T → ℝ≥0) where
  D : ParabolicMeasures B C A H
  p : T → Y
  hl : ∀ b, A ≤ C.centralizer (p b)
  hr : ∀ b, H ≤ B.centralizer (D.P.j (p b))
  jac : ∀ᶠ b in l, D.P.Jacobian (p b) (a b)
  y : Y
  hy : A ≤ C.centralizer y
  bounded : ∃ L : Set M, IsCompact L ∧ ∀ᶠ b in l, ∃ d ∈ L, ∀ x,
    cosetOrbit C (p b) (hl b) x = C.left d (cosetOrbit C y hy x)

namespace ParabolicMotion
variable (U : ParabolicMotion B C A H l a)

def locallyFinite : Prop :=
  ∀ L : Set Y, IsCompact L → U.D.l.ν (cosetOrbit C U.y U.hy ⁻¹' L) ≠ ∞

def measure (b : T) : Measure (LeftQuotient H) := (a b : ℝ≥0∞) • U.D.r.ν

def region (S : Set X) (b : T) : Set (LeftQuotient H) :=
  cosetOrbit B (U.D.P.j (U.p b)) (U.hr b) ⁻¹' S

/-- The factor on the ambient quotient is evaluated after the commutator
change in the coordinates of the chosen parabolic. -/
def represents (r : T → LeftQuotient H → ℝ) (h : T → LeftQuotient A × U.D.P.U → ℝ) : Prop :=
  ∀ᶠ b in l, ∀ᵐ s ∂U.D.product,
    r b (U.D.quotient s) = h b (s.1, (U.D.change (U.p b) (U.hl b) s).2.1)

/-- A single adjacent ratio in a chart with a rank one limit. -/
def factor (r : T → LeftQuotient H → ℝ) : Prop :=
  U.locallyFinite ∧ (∀ b, Measurable (r b)) ∧
  ∃ h : T → LeftQuotient A × U.D.P.U → ℝ, (∀ b, Measurable (h b)) ∧ U.represents r h ∧
    ∀ᵐ x ∂U.D.marginal, ∃ c : ℝ, 0 < c ∧ Tendsto (fun b => h b x) l (𝓝 c)

/-- The full product only has to be identified over the reference test region. -/
def onRegion {Z : Type e} (f : LeftQuotient A × U.D.P.U → Z) (K : Set Z)
    (W : T → Z → ℝ) (g : T → LeftQuotient H → ℝ) : Prop :=
  ∀ᶠ b in l, ∀ᵐ s ∂U.D.product,
    let z := f (s.1, (U.D.change (U.p b) (U.hl b) s).2.1)
    z ∈ K → W b z = g b (U.D.quotient s)

end ParabolicMotion

/-- Use compact ambient support to put every adjacent factor in a finite
measure region. Then compare their product on the reference chart. -/
def ParabolicMassStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] {X : Type v} [TopologicalSpace X] [T2Space X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [LocallyCompactSpace M]
    [SecondCountableTopology M] {Y : Type z} [TopologicalSpace Y] [T2Space Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} {A : Subgroup M} {H : Subgroup G}
    {T : Type t} {l : Filter T} [l.IsCountablyGenerated] {a : T → ℝ≥0}
    (U : ParabolicMotion B C A H l a),
    (∀ (r : T → LeftQuotient H → ℝ), U.factor r → ∀ S : Set X, IsCompact S →
      InChart.{t,u,max w u} l U.measure (U.region S) r) ∧
    ∀ (Z : Type e) [MeasurableSpace Z] (μ : Measure Z) (f : LeftQuotient A × U.D.P.U → Z),
      MeasurePreserving f U.D.marginal μ → ∀ K : Set Z, MeasurableSet K → 0 < μ K → μ K ≠ ∞ →
      ∀ (W : T → Z → ℝ), (∀ b, Measurable (W b)) →
      ∀ (J : Type) [Fintype J] (V : J → ParabolicMotion B C A H l a)
      (r : J → T → LeftQuotient H → ℝ), (∀ j, (V j).factor (r j)) →
      (∀ j, (V j).D.r.ν = U.D.r.ν) →
      (∀ j b, (V j).D.P.j ((V j).p b) = U.D.P.j (U.p b)) →
      U.onRegion f K W (fun b x => ∏ j, r j b x) → PositiveMass l μ K W

end Langlands.Endoscopy.Weighted.Unramified
