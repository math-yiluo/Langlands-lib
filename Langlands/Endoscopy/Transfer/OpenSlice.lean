import Langlands.Endoscopy.Transfer.SemisimpleDescent

/-! # Local openness of twisted semisimple descent -/

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.Descent
open Langlands.GroupScheme SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances
universe u

/-- At every sufficiently small point of the connected centralizer,
the conjugation map sends products of neighborhoods to neighborhoods.
Both factors can be restricted after choosing the point. -/
def OpenSliceStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {θ : G ≅ G} (s : Slice θ M), IsConnectedReductive G → FiniteGeometricOuterOrder θ →
    ∀ᶠ z in 𝓝 (1 : rationalPoints M), ∀ U ∈ 𝓝 (1 : rationalPoints G), ∀ W ∈ 𝓝 z,
      ∀ᶠ y in 𝓝 (s.embed z), ∃ g ∈ U, ∃ x ∈ W,
        (rationalTwist θ).conj g (s.embed x) = y

end Langlands.Endoscopy.Transfer.Descent
