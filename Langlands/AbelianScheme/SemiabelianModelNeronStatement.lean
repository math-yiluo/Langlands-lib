import Langlands.AbelianScheme.GroupSchemeSemiabelianReduction

/-! # Néron models of abelian varieties with a semiabelian group model -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- Semiabelian reduction passes from a group model to the Néron model (Bosch, Lütkebohmert
and Raynaud, *Néron models*, §7.4, Proposition 3). Let `V` be a discrete valuation ring with
fraction field `K`, let `B` be an abelian variety over `K` with a Néron model `N`, and let `G`
be a smooth, separated, quasi-compact commutative group scheme over `V` whose generic fibre
is isomorphic to `B` as a commutative group scheme. If the geometric special identity
component of `G` is an extension of an abelian variety by a split torus, then so is that of
`N`. -/
def SemiabelianModelNeronStatement : Prop :=
  ∀ (V K : Type u) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K]
    (B : AbelianScheme (Spec (CommRingCat.of K))) (N : NeronModel V K B)
    (G : CommGroupScheme (Spec (CommRingCat.of V))),
    Smooth G.X.hom → IsSeparated G.X.hom → QuasiCompact G.X.hom →
      Nonempty (B.toCommGroupScheme ≅
        (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion V K)).obj G) →
      G.HasGeometricSemiabelianReduction → N.HasGeometricSemiabelianReduction

end Langlands.AbelianScheme
