# Extending a character basis of a torus through a field tower

Let \(k\subseteq L\subseteq K\) be a tower of fields, \(G\) a group scheme over
\(k\), \(\rho\colon G\to GL_n\) a matrix representation and \(i\colon T\to G\)
a homomorphism from a commutative group scheme \(T\) over \(k\). This file
shows that a basis of \(L^n\) consisting of character vectors of
\(\rho_L\circ i_L\) stays a basis of character vectors of
\(\rho_K\circ i_K\) over \(K\), and uses it to compute Laurent orders of orbit
vectors over \(K\).

## Point matrices

`pointMatrix_apply_eq_appTop`: an entry of the matrix of \(\rho\) at a
point \(x\) is the pullback, along the underlying scheme morphism of \(x\)
followed by \(\rho\), of the corresponding coordinate function of \(GL_n\).
So the matrix depends only on the underlying scheme morphism of the point.

## Extending a basis

For a basis \(b\) of \(L^n\), `basisExtend b` is the basis of \(K^n\) whose
vectors are the images of the vectors of \(b\) (`basisExtend_apply`). Its
coordinate matrix is the image of the coordinate matrix of \(b\)
(`basisCoordinateGL_basisExtend`). It is defined as the image of the standard
basis under the inverse of that image matrix.

## Tower comparisons

`scalarMap_algebraBaseMap`: for a scheme \(U\) over \(K\), the scalar map
\(L\to\Gamma(U)\) of \(U\) viewed over \(L\) is the scalar map of \(U\)
composed with \(L\to K\).

`Langlands.AbelianScheme.NeronBaseChange.baseChangeCompIso_hom_fst_fst`: the comparison isomorphism
\((H_L)_K\cong H_K\) for the two successive base changes, followed by the two
first projections, is the first projection of the direct base change.

## Character vectors

`mem_characterSpace_baseChange_tower`: let \(c\colon \operatorname{Spec}K\to
\operatorname{Spec}k\) be the composite of the two structure morphisms and
\(\theta\) a character of \(T_L\). If \(w\in L^n\) lies in the
\(\theta\)-character space of \(\rho_L\circ i_L\), then its image in \(K^n\)
lies in the character space of \(\rho_K\circ i_K\) for the character of
\(T_K\) obtained from \(\theta\) through the Library's tower extension of
characters `towerCharacterOf`.

The proof checks the eigen-equation at every point \(x\) of \(T_K\) over a
test scheme \(U\). The point \(x\) gives a point \(x'\) of \(T_L\) over \(U\)
viewed over \(L\), through the comparison \((T_L)_K\cong T_K\) and the points
of a base change. Both matrices of \(\rho\) at the images of \(x\) and \(x'\)
in \(G\) come from the same underlying scheme morphism, so they agree by
`pointMatrix_apply_eq_appTop`. The character values agree by the Library's
`characterLattice_baseChange_points`, and the scalars agree by
`scalarMap_algebraBaseMap`. So the eigen-equation for \(w\) at \(x'\) is the
required eigen-equation at \(x\).

## Laurent orders over the larger field

`cocharacterOrbitVector_order_iff_tower`: suppose \(T\) is affine over
\(k\), \(b\) is a basis of \(L^n\) with \(b_a\) in the
\(\theta_a\)-character space of \(\rho_L\circ i_L\) for every \(a\), \(\nu\)
is a cocharacter of \(T_L\), \(u\in K^n\) and \(m\in\mathbb Z\). Let
\(\nu_K\) be the cocharacter of \(T_K\) given by the Library's
`cocharacterLattice.towerExtension`. Then every coordinate of the orbit
vector \(\rho_K(i_K(\nu_K(t)))u\in K[t,t^{-1}]^n\) has no terms of degree
below \(m\) if and only if
\(m\le\langle\theta_a,\nu\rangle\) for every \(a\) with
\((B u)_a\ne 0\), where \(B\) is the image in \(GL_n(K)\) of the matrix
`basisCoordinateGL b`, which sends a vector of \(L^n\) to its coordinates in
the basis \(b\).

Proof: apply `cocharacterOrbitVector_order_iff_of_characterBasis` over
\(K\) to the basis `basisExtend b` and the extended characters, whose
membership is `mem_characterSpace_baseChange_tower`. Then rewrite the
coordinate matrix by `basisCoordinateGL_basisExtend` and the pairing by the
Library's `cocharacterLattice.pairing_towerExtension`, which says that the
tower extensions of characters and cocharacters preserve the pairing.
