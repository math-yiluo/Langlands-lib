import Langlands.Endoscopy.Weighted.DensityPiece

/-! # Finite stabilizer fibers for unipotent densities -/

noncomputable section
open Filter Topology MeasureTheory Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight

universe t m e u v

attribute [local instance] radicalTop radicalMeasurable
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- Keep the orbit, test and weight, using the smaller group for descent. -/
def MovingOrbit.restrict {I : Type} {F : Type t} [Field F]
    {M : Type u} [Group M] [TopologicalSpace M] {X : Type v}
    {B : TwistedSpace M X} {A H : Subgroup M} (P : MovingOrbit F I B H) (le : A ≤ H) :
    MovingOrbit F I B A where
  p := P.p
  hp b := le.trans (P.hp b)
  ω := P.ω
  hω a := P.hω ⟨a.val, le a.property⟩
  f := P.f
  v := P.v
  hv b a := P.hv b ⟨a.val, le a.property⟩
  δ := P.δ

/-- Lift a parametrization of the large-subgroup quotient to the small-subgroup
quotient, summing over the intermediate left cosets with counting measure. -/
def ComponentSumStatement : Prop :=
  ∀ {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {A H : Subgroup M} (le : A ≤ H) {dg : Measure M} [dg.IsHaarMeasure]
    (m : OrbitMeasure dg A) (n : OrbitMeasure dg H), Components le m n →
    ∀ {X : Type v} [MeasurableSpace X] (ρ : Measure X) (f : X → M), Measurable f →
      MeasurePreserving (fun x => leftQuotientMap H (f x)) ρ n.ν →
      m.ν = Measure.sum (fun i : LeftQuotient (A.subgroupOf H) =>
        ρ.map (fun x => leftQuotientMap A (i.out.val * f x)))

/-- Use the same density and heights to cover the quotient by the smaller
stabilizer, with its specified compatible measure. -/
def DensityCoverStatement : Prop :=
  ∀ {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {S : Finset (I → ℤ)} {R : RadicalOrbit F S}
    {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {X : Type v} {B : TwistedSpace M X} {A H : Subgroup M} {P : MovingOrbit F I B H}
    {le : A ≤ H} {dg : Measure M} [dg.IsHaarMeasure] {m : OrbitMeasure dg A} {n : OrbitMeasure dg H},
    Components le m n → ∀ {D : DensityData.{t,m} R} (T : D.Presentation P n.ν),
    Continuous T.j → Continuous T.k →
    ∀ {d : ℕ} {Q : D.Coordinates} {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {Φ : Finset E} {a : Submodule ℝ E}, IsRootSet Φ → IsLeviSpace Φ a →
      ∀ {L : (Q.chart d).LeviData Φ a} (V : OrbitChart.ExtremalData L)
        (w : V.Λ → Torus F I → (D.idx → F) → V.κ → F),
        T.Heights V w → V.Denominators w → V.Bounds w → (P.restrict le).Cover.{t,m,e,u,v} S m.ν

def DensityComponentsStatement : Prop :=
  ComponentSumStatement.{u,max t m} ∧ DensityCoverStatement.{t,m,e,u,v}

end Langlands.Endoscopy.Weighted.Unramified
