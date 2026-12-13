# Extracting a simple variety from a Frobenius root

`Langlands.AbelianVariety.simpleFrobeniusFactor` proves the simple-factor
step of Tate's §3, Lemma 1, p. 100, for the minimal polynomial. The argument
uses schematic images and works over the given finite field throughout.

Let \(F\) be the rational Frobenius on \(A\), let \(M\) be its rational
minimal polynomial, and let \(\alpha\) be the specified complex root.
The comparison `end0ToAbelianScheme` is injective and preserves Frobenius,
so we can calculate \(M\) in the rational category of abelian schemes.
Frobenius is integral, and `abelianVarietyFrobeniusWeil` gives the
algebraicity of \(\alpha\). Write \(P\) for the minimal polynomial of
\(\alpha\) and \(M=PQ\). Then \(x=Q(F)\) satisfies \(P(F)x=0\).
If \(x=0\), then \(M\) divides \(Q\), contrary to \(\deg P>0\).

Clear denominators in \(x\) and factor the resulting homomorphism as a
surjection onto its schematic image followed by a closed immersion.
The surjection has a section up to multiplication by a positive integer,
so \(P(F)\) kills the inclusion of the image. Naturality of Frobenius
extends by induction to rational polynomials in Frobenius. The inclusion
has a retraction up to multiplication by a positive integer, and cancellation
in the rational category shows that \(P\) annihilates Frobenius on the image.
The same argument restricts this identity to every abelian subvariety.

The image has positive dimension since the nonzero \(x\) factors through it
up to a nonzero scalar. To justify this criterion, `positive_iff` equates
positive dimension with nontriviality of the rational endomorphism ring.
If the rational identity vanishes, finite freeness of integral Hom implies
that the integral identity vanishes too. Then the identity factors through
the zero section, so the space has at most one point. Conversely, in
dimension zero the zero section is a full-dimensional closed immersion
and hence an isomorphism. Indeed any proper closed subset of the irreducible
target has strictly smaller dimension, and the target is reduced.

Choose a positive-dimensional abelian variety of least dimension among
those annihilated by \(P\) in this sense. Every positive-dimensional
closed abelian subvariety has at least this dimension and thus fills it,
proving simplicity. The rational endomorphism ring is nontrivial, so the
monic irreducible annihilator \(P\) is the minimal polynomial as required.
