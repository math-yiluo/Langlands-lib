# Gluing and changes of the test algebra

Fix a finite set of closed points of a curve and coordinates over their
residue fields. For a map of test algebras $A\to B$, `refinement` gives a
map of the two patch diagrams over $X_B\to X_A$, given arrows from the
punctures to the complements. This is an internal application of
`FamilyDisc.toFamily_naturality` and the naturality of `Loop.puncture`.
The map of complements restricts the curve map. On the discs and
punctures the maps are coproducts of the maps on power series and Laurent
series induced by $k(v)\otimes_k A\to k(v)\otimes_k B$. The square with
the inclusion in the discs commutes componentwise. The square with the
complements commutes because the open immersion is a monomorphism.

For a smooth separated curve over a perfect field,
`CartierDiagramStatement` supplies `intoAway` and `isCartierPatch`, and
`change` applies `refinement` to these choices. Given also
`CartierPatchingStatement`, `torsorEquivalence` identifies the global
fppf torsors under a flat affine group locally of finite presentation
with patches over the complement and the disjoint union of the discs.
With `CartierSectionStatement` as well, `pairsEquivalence` gives the same
result for torsors with an equivariant map to an affine target. Both use
the actual restriction functor, with arrows on the two pieces required
to commute on the union of punctures. The resulting refinement is the
input for `Patch.BaseChange.glueIso` and `Patch.BaseChange.gluePairsIso`
from `TorsorPatchGluing`. The three Cartier statements remain hypotheses
of these applications.
