import Langlands.Endoscopy.Generic.OrbitSymmetry

/-! # Quotient integration for the orbits of a germ expansion -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis HarmonicAnalysis.Distribution
open QuotientIntegration ActionOrbital MulAction
universe g i v o k

/-- The distribution is given by integrable tests on the left quotient
with compatible Haar measures on the group and the stabilizer. -/
def QuotientOrbital {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    {Y : Type} [TopologicalSpace Y] [MulAction G Y] (x : Y) (D : Distribution Y) : Prop :=
  let S := stabilizer G x
  ∃ (_ : MeasurableSpace (LeftQuotient S)) (_ : BorelSpace (LeftQuotient S))
    (ν : Measure (LeftQuotient S)),
    (∃ (_ : MeasurableSpace S) (_ : BorelSpace S) (_ : MeasurableMul S)
      (ds : Measure S) (_ : ds.IsHaarMeasure) (_ : ds.IsMulRightInvariant),
      IsCompatible S μ ds ν) ∧
    (∀ f : SchwartzBruhat Y, Integrable (orbitFunction G x f) ν) ∧
    ∀ f : SchwartzBruhat Y, D f = orbitalIntegral G x ν f

/-- Support and invariance of one distribution on the ambient space. -/
def OrbitSupport (G : Type g) [Group G] [TopologicalSpace G]
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
    (x : Y) (D : Distribution Y) : Prop :=
  D.support = closure (orbit G x) ∧
    ∀ g : G, pushforward (Homeomorph.smul g) D = D

/-- The regular orbits are open in a closed set containing all the
orbits of the expansion. Lower orbits need not be relatively open. -/
def QuotientOrbitsStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {ψ : UnitaryAdditiveCharacter F}
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    {I : Type i} {π : CharacterFamily.{g,i,v} G I} {O : Type o} [Fintype O]
    (A : GermModel.{g,i,v,o,k} ψ μ π O) [ContinuousSMul G A.Y]
    (z : A.D.K → A.Y) (N : Set A.Y),
    letI := t2Space_of_finiteDimensional F A.Y
    IsClosed N → (∀ a, orbit G (A.x a) ⊆ N) → (∀ j, orbit G (z j) ⊆ N) →
    (∀ a, IsClosed (N \ orbit G (A.x a))) →
    (∀ a b, A.x a ∈ orbit G (A.x b) → a = b) →
    (∀ a j, A.x a ∉ orbit G (z j)) →
    (∀ a, QuotientOrbital μ (A.x a) (A.D.regular a)) →
    (∀ j, QuotientOrbital μ (z j) (A.D.lower j)) →
    A.Orbital ∧ (∀ a, InvariantOrbital G (A.x a) (A.D.regular a)) ∧
    (∀ a, OrbitSupport G (A.x a) (A.D.regular a)) ∧
    (∀ j, OrbitSupport G (z j) (A.D.lower j)) ∧
    ∀ a, (∀ b, b ≠ a → A.x a ∉ (A.D.regular b).support) ∧
      ∀ j, A.x a ∉ (A.D.lower j).support

end Langlands.Endoscopy.Generic
