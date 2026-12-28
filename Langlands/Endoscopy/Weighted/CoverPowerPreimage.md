# Restriction of a power section to a full preimage

This is a scheme calculation for the covering comparison of Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §4.4, pp. 144–146. It allows
the power section of the central product to be used for stabilizers.

Suppose \(\pi:A\to G\) admits a scheme map \(s:G\to A\) for which both
composites are the \(n\)-th power. Let \(P\hookrightarrow A\) be the full
preimage of \(T\hookrightarrow G\), tested on all schemes over the base.
`PowerSection.onPreimage` constructs the induced map \(P\to T\) by using
the inclusion of \(P\) as a generalized point of \(A\). Multiplicativity
follows after composing with the monomorphism \(T\hookrightarrow G\).
The image under \(\pi\) of \(s\) on \(T\) is the \(n\)-th power of the
inclusion of \(T\), so \(s\) on \(T\) factors through \(P\). Cancelling
the respective inclusions proves both power identities with exponent \(n\).

For \(\pi:Z\times H\to G\) given by \((a,b)\mapsto z(a)i(b)\), assume
\(z\) central with image in \(T\). Suppose \(W\hookrightarrow H\) is the
full preimage of \(T\) under \(i\). `productInclusion` keeps the \(Z\)
coordinate and applies this inclusion in the other coordinate. It is
monic, and its image consists exactly of points with second coordinate in
\(W\). Cancelling \(z(a)\) in the subgroup \(T\) now identifies this image
with the full preimage of \(T\) under \(\pi\). For commutative \(Z,W,T\),
`onProduct` gives the resulting morphism \(Z\times W\to T\) in the
category of commutative group schemes, its compatibility with the ambient
product, and existence of its two-sided power section.
