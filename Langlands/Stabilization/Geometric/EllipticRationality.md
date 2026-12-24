# Global classes in the extended elliptic domains

In §7, p. 93 of *A stable trace formula I. General expansions*, Arthur
defines the extended elliptic sets by inverse transfer from ordinary
elliptic indices and by images of stable elliptic indices on the
auxiliary groups. To apply admissibility as in §1 to these sets, one
needs to know when the Weyl tuple comes from one global polynomial.
`EllipticRationalityStatement` gives a reduction of that question to
compatibility of transfer on global classes.

## Global parts

A stable semisimple part is `GlobalPart` if the locus over it contains
either the localization of a point on a global component of \(G\), or
a tuple matching a point on a global quasi-split inner form. In the
second case `MatchesPoint` uses the enlarged local frames to compare
each coordinate by geometric conjugacy to the localization of that
same point of \(G^*(F)\). Representatives may be chosen anywhere in
the locus, which includes the central translates of the orbits.

The first conclusion is that the image of this locus by the Weyl
tuple is a singleton given by one polynomial in \(F[X]\).

## Transfer and induction

`AuxiliaryTransfer.PreservesGlobalParts` is an explicit external input
on the class correspondence. For any stable auxiliary index over a
global part with a defined image, the target part must again be global.
It involves neither the coefficients nor the elliptic sets. This
compatibility is additional to matching of tests and linear forms.

Take a collection of coefficient problems closed under the auxiliary
choices, with `Uses` relating the lower inputs to the smaller families.
Assume this class compatibility at each step. The induction uses the
extended elliptic set for each smaller auxiliary group, restricted to
stable indices. The equal derived dimension step is allowed from a
non-quasi-split group to the quasi-split case.

Every index of \(\Delta^{\mathcal E}_{\rm ell}\) and
\(\Gamma^{\mathcal E}_{\rm ell}\) then lies over a global part,
including indices outside the admissible range. In particular the
polynomial required by `EllipticImagePolynomials` exists. With the
support assumptions `EllipticInputs`, every admissible part on which
the invariant input or one of the lower elliptic inputs is nonzero
satisfies `RationalAdmissible`. This last conclusion is for use with
the admissible tests in Lemma 7.2.
