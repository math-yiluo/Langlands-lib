import Langlands.BruhatTits.SpecialCompact.SemistandardParabolicSplitting
import Langlands.Representation.Plancherel.CommonLeviCompactSplitting

/-! # A special compact subgroup splits along two cocharacters with one Levi

For an open subgroup `K` of `G(F)` that has representatives of every relative Weyl class and
factors along every standard parabolic of a generic cocharacter (Renard, Théorème V.5.1 (2)
and (3)), and for two cocharacters `t, m` of the maximal split torus whose pairings vanish at
the same relative roots, every point of `K ∩ U(m)` is a product `a b` with
`a ∈ K ∩ U(t⁻¹) ∩ U(m)` and `b ∈ K ∩ U(m) ∩ U(t)`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Plancherel.StandardIntertwining.CommonLeviSplitting

local instance specialSplitsAlongAffine {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] : IsAffine G.X.left :=
  isAffine_of_isAffineHom G.X.hom

local instance specialSplitsAlongTopology {F : Type u} [Field F] [TopologicalSpace F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    TopologicalSpace (RationalPoint F G.X) :=
  rationalPointTopology F G.X

/-- **Splitting of a special compact subgroup along two cocharacters with one Levi.** Let `F`
be a nonarchimedean local field, `G` a connected reductive group over `F`, `i : S → G` a
maximal split torus and `ν` a generic cocharacter of `S`. Let `K` be an open subgroup of
`G(F)` such that every relative Weyl class has a representative in `K` and
`K ∩ P_J = (K ∩ M_J)(K ∩ U_J)` for every standard parabolic `P_J` of `ν`. If two cocharacters
`t, m` of `S` have pairings that vanish at exactly the same relative roots, then
`SplitsAlong K t m`: every `g ∈ K ∩ U(m)` is `a b` with `a ∈ K ∩ U(t⁻¹) ∩ U(m)` and
`b ∈ K ∩ U(m) ∩ U(t)`, where `U(ψ)` is the group of rational points of the dynamic radical
of `ψ`. -/
def SpecialCompactSplitsAlongStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {S : CommGroupScheme (Spec (CommRingCat.of F))}
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom] {i : S.toGrp ⟶ G},
    IsConnectedReductive G → IsMaximalSplitTorus i →
    ∀ {ν : cocharacterLattice S}, IsGenericCocharacter i ν →
    ∀ K : OpenSubgroup (RationalPoint F G.X),
      BruhatTits.SpecialCompact.HasWeylRepresentatives i K.toSubgroup →
      BruhatTits.SpecialCompact.HasParabolicFactorization i ν K.toSubgroup →
    ∀ t m : cocharacterLattice S,
      (∀ α ∈ relativeRoots i, latticePairing S α t = 0 ↔ latticePairing S α m = 0) →
      SplitsAlong K (CommGroupScheme.groupHom t ≫ i) (CommGroupScheme.groupHom m ≫ i)

end Langlands.Plancherel.StandardIntertwining.CommonLeviSplitting
