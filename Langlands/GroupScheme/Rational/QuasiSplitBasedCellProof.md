# Finite Galois pinning data from a rational Borel

`quasiSplitBasedCell` proves `QuasiSplitBasedCellStatement`. The construction
of the base follows `starActionQuasiSplit`, with the change of field used in
`isInducedTorus_of_borelMaximalTorus`.

Choose a geometric Borel $B$ over $k$ and a maximal torus $T$ of $G$ in it.
Take a finite Galois splitting field $L$ for $T$ by
`torusFiniteGaloisSplitting`. The torus stays maximal and $B_L$ is a Borel.
For the split pair over $L$ choose a reduced root datum. The converse part
of `regularCocharacterBorel` gives a regular cocharacter of $T_L$ defining
$B_L$. Use the base of this cocharacter. The roots positive for the base
are exactly the roots of $T_L$ on $B_L$ by the description of roots in a
dynamic parabolic. Since $T$ and its inclusion in $B$ are defined over $k$,
`IsRootDatumOf.galoisRootIndexEquiv_mem_support_iff` gives invariance of the
simple roots as a set. A choice of root vectors completes the pinning.

For a ground-field cocharacter satisfying the stated regularity condition,
use `Dynamic.Affine.parabolicHom` as the representing closed inclusion.
The dynamic parabolic commutes with scalar extension, as does the
composition of the cocharacter with the torus inclusion. Over $L$,
`isGeometricBorel_of_regular_of_isSplitTorus` now applies. Reflecting the
geometric Borel condition along $L/k$ proves the assertion for the original
inclusion. This last argument works for every such cocharacter, regardless
of the chamber in which it lies.
