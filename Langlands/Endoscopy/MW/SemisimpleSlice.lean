import Langlands.Endoscopy.SimultaneousTransfer.Source

/-! # Local descent at a twisted semisimple element -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Langlands.GroupScheme
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.MW
open SimultaneousTransfer Langlands.AlgebraicGeometry.PointTopology
universe u

/-- Twisted classes near a semisimple element meet any small translate of
its centralizer. The multiplier also centralizes the translated element. -/
def SemisimpleSliceStatement : Prop :=
  ∀ {F : Type u} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {α : G ≅ G} {p : rationalPoints G},
    IsConnectedReductive G → FiniteGeometricOuterOrder α → TwistedSemisimple α p →
    let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    ∀ U ∈ 𝓝 (1 : rationalPoints G), ∀ᶠ q in 𝓝 p, ∃ z ∈ U,
      z ∈ (rationalTwist α).centralizer p ∧ z ∈ (rationalTwist α).centralizer (z * p) ∧
      ∃ g, (rationalTwist α).conj g (z * p) = q

end Langlands.Endoscopy.MW
