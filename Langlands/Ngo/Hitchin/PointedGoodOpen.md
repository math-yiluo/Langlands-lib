# The good open of a pointed defect stratification

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§5.6.5–6
(p. 101), Proposition 5.7.2 (pp. 103–104) and §§7.8.1–2
(pp. 132–133), uses the closed upper loci of the defect to isolate an open
over which the codimension inequalities for δ-regularity hold.
`PointedGoodOpenStatement` separates the argument on one base from the
degree estimate for the twisted pointed Hitchin base.

## A single base

Let \(p:B\to A\) be the projection from the base under consideration, and
let \(\Delta\) assign a natural number to each geometric point of \(A\).
Write \(\delta(x)\) for `deltaAtPoint A Δ (p x)`, computed over an
algebraic closure of the residue field of \(p(x)\). Write \(B_d\) for
`pointedAnisotropicDeltaStratum p (deltaAtPoint A Δ) d`. Its codimension
is the infimum of the coheights of its points, with value \(\infty\) for
the empty set.

`deficientLevels p Δ` consists of the \(d\) with
\(\operatorname{codim}_B B_d<d\). By `IsGoodOpen`, a point belongs to
the good open exactly when its defect is smaller than every such \(d\).
`GoodOpenCriterion` asserts that closed upper loci suffice for existence
and uniqueness. If \(d_0\) is the first deficient level, the complement is
\(\bigcup_{m\ge d_0} B_m\). If no level is deficient the whole base is
good. In particular, if every deficient level exceeds \(b\), the good
open contains all points of defect at most \(b\).

For the comparison with §7.1, assume `DeltaExtensionInvariant A Δ`.
Take any flat \(r:S\to B\) with image in this open and a commutative
group scheme \(P/S\) smooth of fixed relative dimension. At every
geometric point \(z\) of \(S\) assume that the identity component of the
fibre of **this group** has Chevalley affine rank \(\Delta(p r z)\),
with arbitrary abelian rank. This is the fibre comparison required of a
Picard realization in §§5.6.6 and 7.8.1. The criterion identifies
`affineDimensionStratum P d` with the pullback of \(B_d\), asserts
`IsDeltaRegular P` and bounds the minimum affine dimension on any subset
of \(S\) by its codimension. This form allows passage to flat charts.
It leaves the construction of the group and the fibre comparison separate.

## Uniform bound

`PointedGoodEscape` uses a smooth proper geometrically connected
projective curve over a finite field, a split pinning in good
characteristic, its identification with the given reduced root datum,
and a pinning-preserving twist by a finite group. The finite étale
surjective frame represents the twisting torsor. Fix also the toral
twist, dilation and Weyl model. For any \(b\) there is a degree threshold
such that for every line bundle with square root and degree strictly
above this threshold, the following holds on a quasi-compact locally
finite type scheme representing the space of sections.

The cameral defect with the character lattice and its deck action is
invariant under extensions of geometric fields. For every mark and
every open \(Q\) of the pointed space, the levels pulled back to \(Q\)
have the reduced realizations of `HasDeltaLoci`. The good open computed
using codimensions **in \(Q\)** contains all points of defect at most
\(b\). One can take \(Q\) to be the pointed anisotropic open. The
threshold precedes the choice of line bundle, representing scheme, mark
and open. This is the bounded part of the stratification obtained by
combining the closed upper loci with the estimate of §5.7.2. It does
not assert the full conjecture of §7.8.1.
