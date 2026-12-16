# Homomorphisms from smooth connected affine groups to proper groups

`Langlands.GroupScheme.AffineProperHomZeroStatement` says that over an
algebraically closed field \(k\), every group scheme homomorphism from a
smooth connected affine group \(G\) to a proper group scheme \(H\) is zero.
Here zero means the homomorphism that factors through the identity section
of \(H\). Neither group is required to be commutative.

This is an auxiliary assertion for the canonical Chevalley decomposition
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.1.4–5,
printed pp. 111–112. Restricting one abelian quotient map to the smooth
connected affine kernel of another gives a homomorphism of the indicated
kind. Its vanishing allows descent through the second quotient map.

The general formulation comes from factoring a homomorphism through the
affine quotient of \(G\) by its scheme-theoretic kernel. The induced
monomorphism into \(H\) is a closed immersion of algebraic groups, making
this quotient proper as well. A proper connected reduced scheme over \(k\)
has only constant maps to affine schemes. Applied to the identity of the
smooth connected affine quotient, this forces it to be trivial.
