import Langlands.Endoscopy.Generic.GermSymmetry

/-! # Outer action on regular orbital measures -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis Filter MulAction
universe g i v o k

/-- Integration on the orbit itself. No compactness of the intersection of
an ambient compact set with the orbit is required. -/
def InvariantOrbital {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    (G : Type g) [Group G] [MulAction G Y] (x : Y) (D : Distribution Y) : Prop :=
  LocallyCompactSpace (orbit G x) ∧ SecondCountableTopology (orbit G x) ∧
  ∃ ν : Measure (orbit G x), IsFiniteMeasureOnCompacts ν ∧
    (∀ g : G, MeasurePreserving (fun u : orbit G x => g • u) ν ν) ∧
    ∀ f : SchwartzBruhat Y, D f = ∫ u : orbit G x, f u.val ∂ν

/-- A linear involution intertwining the actions and fixing the orbit of
one representative of each regular class preserves the orbital measures. -/
def OrbitSymmetryStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {ψ : UnitaryAdditiveCharacter F}
    {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SigmaCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    {I : Type i} {π : CharacterFamily.{g,i,v} G I} {O : Type o} [Fintype O]
    (A : GermModel.{g,i,v,o,k} ψ μ π O) (c : G ≃ₜ* G) (E : A.Y ≃L[F] A.Y),
    ContinuousSMul G A.Y → Function.Involutive E →
    (∀ᶠ x in 𝓝 (1 : G), E.symm (A.e.symm x) = A.e.symm (c.symm x)) →
    (∀ x y, A.β (E x) (E y) = A.β x y) →
    (∀ (g : G) x, E (g • x) = c g • E x) →
    (∀ r, E (A.x r) ∈ orbit G (A.x r)) →
    (∀ r, InvariantOrbital G (A.x r) (A.D.regular r)) → A.Symmetry c

end Langlands.Endoscopy.Generic
