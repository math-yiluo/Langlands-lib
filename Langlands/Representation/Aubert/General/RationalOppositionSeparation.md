# Separation on a proper self-associated Levi

`RationalPointFamily.RationalOppositionSeparationStatement` is an internal
statement about a connected reductive group over a nonarchimedean local
field. Use a maximal split torus, a generic cocharacter and the resulting
canonical relative Coxeter system. Let $K$ be any proper set of simple roots
with `associatedSubset` equal to $K$. For a torus normalizer lift $n$ of
`longestRep` for $K$, let $e$ be a topological automorphism of the actual
standard Levi $M_K$ acting by $x\mapsto nxn^{-1}$ on ambient points.

The assertion is that there are a point $z$ of the abstract center of
$M_K$ and a homomorphism $\chi:M_K\to(\mathbb C,+)$ with open kernel such
that $\chi(ez)\ne\chi(z)$. The topology is induced by the point topology.
The quantifiers include every such lift and specified automorphism. The
statement concerns the literal subgroup in the ambient rational points.

## Origin

The criterion is motivated by natural transformations into pullbacks by
Levi opposition. For example, equivariance and naturality for $z$ force
their image to be fixed by $(ez)z^{-1}$. The asserted character makes it
possible to test that element on unipotent self-extensions.

The geometric basis is the formula
`associatedLeviCenterConjugationEquiv_standardUniformizer` in
`Langlands.Representation.Aubert.General.RationalAssociatedCentralCharacterSigns`.
It relates an associated standard cocharacter evaluated at a uniformizer
to the inverse of the original central point. An omitted root distinguishes
the two directions on the split torus. The relevant way to detect a
noncompact central direction on the whole Levi is by valuations of rational
characters, as in `Langlands.Representation.Plancherel.RationalCharacterValuation`.
This module states the separation criterion and supplies no proof.
