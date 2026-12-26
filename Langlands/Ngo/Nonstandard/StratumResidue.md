# Generic Galois action on a support summand

`ordinaryResidueRepresentation` is the residue Galois action on the stalk of
an ordinary cohomology sheaf of a bounded constructible complex.
`residueRepresentationIso` gives the equivariant comparison for isomorphic
sheaves. Along a morphism surjective on local rings, semisimplicity is
equivalent to semisimplicity after restriction, in each degree. Indeed the
residue fields are isomorphic, so `residueRepresentation_semisimple_pull_iff`
applies, and ordinary cohomology commutes with pullback.

Suppose $X$ is of finite type over a finite field or a geometric field as
in `IsFiniteOrGeometric`, with characteristic different from $\ell$.
For a simple perverse sheaf $K$ and the generic point $x$ of its closed
support, `heartResidueRepresentation_semisimple_at_support` proves that
$G_{\kappa(x)}$ acts semisimply on every ordinary stalk $H^m(K)_{\bar x}$.
The proof uses `simpleStratum` to write $K$ as the closed direct image of
an intermediate extension on the reduced support. The lift of $x$ specializes
to every point of the support and thus belongs to the given nonempty smooth
affine open. The closed immersion counit and the intermediate extension
restriction isomorphism identify the two successive pullbacks with the
simple perverse sheaf on this open. There it is a shifted lisse sheaf.
In degree $-d$, for $d$ the relative dimension of the open, the result
follows from generic lisse monodromy. In other degrees its ordinary
cohomology vanishes.

`IsSupportSummand.semisimple_at_generic` applies this to a retract $C$ of a
complex $A$ with `SplitPerverseDegrees`. In each perverse degree $n$, the
projector selecting support $Z$ cuts out a split object $S_n$. Every simple
retract of $S_n$ has support $Z$, so finite length induction gives
semisimplicity at a generic point of $Z$ for every $n$ and every ordinary
degree $m$. No regularity of $X$ or of the whole support is needed.

This is a derived input to the passage from a generic row to a special
row in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.7, proof of
Proposition 7.7.4, pp. 129–131. It addresses the representation on the
generic row. Equivariance of the cap product and its specialization are
separate questions.
