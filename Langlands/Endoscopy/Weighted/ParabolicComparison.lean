import Langlands.Endoscopy.Weighted.MassProduct
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicOrbit
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicTest

/-! # Joint orbital and parabolic measures for a regular shift -/

noncomputable section
open MeasureTheory Langlands.QuotientIntegration Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer
open scoped NNReal ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w z t

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {Y : Type z} [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace M Y}
  {A : Subgroup M} {H : Subgroup G}

/-- Iwasawa measures and compatible measures on the two stabilizers and
quotients. These data stay fixed as the Levi point moves. -/
structure ParabolicMeasures (B : TwistedSpace G X) (C : TwistedSpace M Y)
    (A : Subgroup M) (H : Subgroup G) where
  P : ParabolicChart B C
  dg : Measure G
  [haarG : dg.IsHaarMeasure]
  dm : Measure M
  [haarM : dm.IsHaarMeasure]
  iwasawa : P.Iwasawa dg dm
  l : OrbitMeasure dm A
  r : OrbitMeasure dg H
  e : A ≃ₜ* H
  he : ∀ x : A, (e x).val = P.i x.val
  hp : MeasurePreserving e l.dh r.dh

attribute [instance] ParabolicMeasures.haarG ParabolicMeasures.haarM

namespace ParabolicMeasures
variable (D : ParabolicMeasures B C A H)

abbrev Source := LeftQuotient A × D.P.U × D.P.K

def product : Measure D.Source := D.l.ν.prod (D.P.du.prod D.P.dk)

def quotient : D.Source → LeftQuotient H :=
  quotientProductMap A H D.P.i D.P.uk (fun x => D.he x ▸ (D.e x).property)

/-- Replace the conjugating unipotent by the unipotent multiplying the
conjugate of the Levi point on the right. -/
def change (p : Y) (hl : A ≤ C.centralizer p) (s : D.Source) : D.Source :=
  (s.1, D.P.commutator (cosetOrbit C p hl s.1) s.2.1, s.2.2)

def point (p : Y) (hl : A ≤ C.centralizer p) (s : D.Source) : X :=
  B.conj s.2.2.val (B.right (D.P.j (cosetOrbit C p hl s.1)) s.2.1.val)

/-- The compact factor has been integrated out. -/
def marginal : Measure (LeftQuotient A × D.P.U) :=
  D.P.dk Set.univ • (D.l.ν.prod D.P.du)

def pair {Z : Type t} (p : Y) (hl : A ≤ C.centralizer p)
    (f : LeftQuotient A × D.P.U → Z) (s : D.Source) : LeftQuotient H × Z :=
  (D.quotient s, f (s.1, (D.change p hl s).2.1))

end ParabolicMeasures

/-- The commutator Jacobian scales the common ambient quotient measure.
The chart side retains the prescribed Haar normalization on the compact subgroup. -/
def ParabolicComparisonStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] {X : Type v} [TopologicalSpace X] [T2Space X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [LocallyCompactSpace M]
    [SecondCountableTopology M] {Y : Type z} [TopologicalSpace Y] [T2Space Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} {A : Subgroup M} {H : Subgroup G}
    (D : ParabolicMeasures B C A H) (p : Y) (hl : A ≤ C.centralizer p)
    (hr : H ≤ B.centralizer (D.P.j p)) (a : ℝ≥0), D.P.Jacobian p a →
      Continuous D.quotient ∧ Continuous (D.change p hl) ∧
      (∀ s, cosetOrbit B (D.P.j p) hr (D.quotient s) = D.point p hl (D.change p hl s)) ∧
      MeasurePreserving D.quotient ((a : ℝ≥0∞) • D.product) ((a : ℝ≥0∞) • D.r.ν) ∧
      MeasurePreserving (D.change p hl) ((a : ℝ≥0∞) • D.product) D.product ∧
      ∀ (Z : Type t) [MeasurableSpace Z] (μ : Measure Z) (f : LeftQuotient A × D.P.U → Z),
        MeasurePreserving f D.marginal μ → Measurable (D.pair p hl f) ∧
        Joint ((a : ℝ≥0∞) • D.r.ν) μ (((a : ℝ≥0∞) • D.product).map (D.pair p hl f))

end Langlands.Endoscopy.Weighted.Unramified
