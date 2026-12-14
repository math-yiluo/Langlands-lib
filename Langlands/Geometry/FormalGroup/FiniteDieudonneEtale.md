# Étaleness and Frobenius on the primitive module

For a finite commutative group scheme of $p$-power exponent over a perfect
field of characteristic $p$, assume affine point reconstruction. Then the
scheme is étale if and only if arithmetic Frobenius on its primitive
Dieudonné module is bijective. `etaleFrobenius` packages the forward
implication from `DieudonneCovectorEtaleFrobenius` as a semilinear
equivalence.

For the converse, surjectivity already suffices. Two maps from the
coordinate algebra to a test algebra agreeing modulo a square-zero ideal
agree on all $p$th powers. Every primitive covector is the Frobenius of
another one, so each of its entries is such a power. The uniqueness in
reconstruction (`pointEvaluation_ext`) identifies the maps. This is the
square-zero criterion for formal unramifiedness. The coordinate algebra
is finite over the ground field, hence flat and finitely presented.
It is therefore étale by `Algebra.Etale.of_formallyUnramified_of_flat`.
The Hopf spectrum comparison transports this property to the given group.
