# Isotropy of quadratically split E₇ over totally complex number fields

`numberFieldTotallyComplexTypeE7QuadraticSplitIsotropy` applies to an
affine, locally finite-type simply connected group over a totally
complex number field, with actual Cartan matrix `CartanMatrix.E 7`.
If the group has a split maximal torus after a Galois extension of
degree two, its split rank over the ground field is positive.

Suppose the group is anisotropic. `quadraticSplitMaximalTorus`
gives a maximal torus over the ground field that splits over the
prescribed extension. Over that extension, number its simple roots
by the supplied Cartan data. The sum of the integral Cartan columns
for vertices \(1,3,4,5,6\) gives a cocharacter pairing to two at those
vertices and to zero at vertices \(0,2\). Its derived centralizer over
the extension is pinned on the two adjacent vertices \(0,2\), with
Cartan type \(A_2\).

In the anisotropic case, the nontrivial Galois automorphism acts by
negation on the cocharacters of this torus. Negation preserves the
centralizer, which descends to the ground field.
`SplitPinning.standardLeviDerivedPinning` identifies its
simply connected derived group over the extension with the indicated
Cartan face. The descended derived group would be anisotropic as a
closed subgroup of the original group. Its quadratic type-\(A_2\)
hermitian presentation gives a three-dimensional hermitian form, and
the form's isotropy over a totally complex number field contradicts
anisotropy.

This is the totally complex \(E_7\) case of Platonov and Rapinchuk,
*Algebraic Groups and Number Theory* (1994), §6.8, Lemma 6.31,
printed pp. 379–380 (PDF pp. 389–390). [Chapter 6, Galois cohomology](https://www.sciencedirect.com/science/article/pii/S0079816908620711).
