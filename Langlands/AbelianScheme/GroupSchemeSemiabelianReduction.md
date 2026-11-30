# Geometric semiabelian reduction of a commutative group scheme over a local ring

The module `Langlands/AbelianScheme/GroupSchemeSemiabelianReduction.lean`
extends the notion `Langlands.AbelianScheme.NeronModel.HasGeometricSemiabelianReduction`
of `Langlands/AbelianScheme/PotentialSemistableReductionStatement.lean`
from the group of a Néron model to an arbitrary commutative group scheme over
the spectrum of a local ring.

## Declarations

- `Langlands.CommGroupScheme.HasGeometricSemiabelianReduction`: for a commutative
  ring `V` with `IsLocalRing V` and a commutative group scheme
  `G : CommGroupScheme (Spec V)`, the proposition that there are a commutative
  group scheme `J` over `Spec k̄`, where `k̄ = AlgebraicClosure (ResidueField V)`,
  and a homomorphism `i : J ⟶ G_k̄` such that

  - `i` represents the relative identity component of `G_k̄`
    (`Langlands.GroupScheme.IsRelativeIdentityComponent` of
    `Langlands/GroupScheme/RelativeIdentityComponent.lean`: `i` is an open
    immersion and a `T`-point of `G_k̄` factors through `i` exactly when it
    lies fibrewise in the identity component), and
  - `J` has a `SplitSemiabelianPresentation`: a smooth surjective homomorphism
    onto an abelian variety over `k̄` whose scheme-theoretic kernel is
    isomorphic to a split torus `𝔾_m^r`.

  Here `G_k̄` is `(CommGroupScheme.baseChange (geometricSpecialPoint V)).obj G`,
  the fibre of `G` over the geometric closed point
  `geometricSpecialPoint V : Spec k̄ ⟶ Spec V` of
  `Langlands/AbelianScheme/NeronModel.lean`.
- `Langlands.AbelianScheme.NeronModel.hasGeometricSemiabelianReduction_iff`: for a
  Néron model `N` over a discrete valuation ring,
  `N.HasGeometricSemiabelianReduction ↔ N.group.HasGeometricSemiabelianReduction`.
  The proof is `Iff.rfl`: `N.geometricSpecialFibre` is by definition the base
  change of `N.group` along `geometricSpecialPoint V`, so the two propositions
  are the same.

## Relation to the sources

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models` (printed page `p` is PDF page
`p + 7`), §7.4 (printed p. 181, PDF p. 188): a smooth group scheme `G` of finite
type over a Dedekind scheme has semi-abelian reduction at a closed point `s` if
the identity component `G_s⁰` of its fibre is an extension of an abelian
variety by an affine torus.

The definition reads this condition on the fibre over the algebraic closure
`k̄` of the residue field `k`, where every torus is split, and makes no
smoothness or finiteness assumption on `G`; finiteness conditions are stated
as separate hypotheses where the definition is used. For a group scheme `G`
of finite type over `V`, the identity component of a group scheme of finite
type over a field commutes with extension of the base field, so the
identity component of `G_k̄` is `(G_k⁰)_k̄`, and the condition says that
`(G_k⁰)_k̄` is an extension of an abelian variety by a split torus.
