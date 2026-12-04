# Galois invariance of the Chevalley origin

`ChevalleyOrigin.origin_galoisFixed` proves that the origin of a Galois-compatible pinning
in a split apartment is fixed by coefficient conjugation, provided the order on units
is Galois invariant.

The split apartment class is Galois stable, so the translate of the origin by an
automorphism differs from the origin by a real cocharacter. For a simple root,
simultaneous transport of the root and its normalized root point of coefficient `1`
preserves the valuation at the origin. Both root points have value zero. The
cocharacter therefore pairs to zero with every simple root. Since the simple roots
span the root lattice, the cocharacter lies in the common kernel of the roots and
acts trivially on the apartment.

The proof uses the coefficient compatibility of the pinning and the affine
Galois action on the Chevalley apartment in Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Construction 6.1.21 and §7.9.2.
