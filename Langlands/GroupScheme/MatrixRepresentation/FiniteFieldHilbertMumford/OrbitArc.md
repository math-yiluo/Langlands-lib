# Local-field points on orbits whose closure contains zero

Let \(\rho\colon G\to\mathrm{GL}_n\) be a matrix representation of a group
scheme \(G\) over \(\operatorname{Spec}R\), acting on coefficient space
\(\mathbb A^n_R\) (`coefficientSpace n R`). This file turns the geometric
hypothesis "zero lies in the closure of the orbit of \(v\)" into an arithmetic
one: over a finite field \(L\) it produces a nonarchimedean local field \(F\)
and a point \(x\in G(F)\) over \(L\) with \(\rho(x)v\equiv 0\) modulo the
maximal ideal of \(\mathcal O_F\). In proofs of the Hilbert–Mumford
criterion this is the step that realises a point of an orbit closure by a
curve germ; here the germ is a point over a local field. The existence of
\(F\) and \(x\) is
`Langlands.AlgebraicGeometry.exists_localFieldArc_of_mem_closure_range`
(module
`Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.LocalFieldArc`) applied to the orbit morphism; this file supplies the coordinate computations
around it.

## Definitions

- `coefficientCoord n R j` is the \(j\)-th coordinate function on
  \(\mathbb A^n_R\) (Mathlib's `AffineSpace.coord`), typed as a global section
  of `coefficientSpace n R`.
- `coefficientSpaceSpecIso n R` is Mathlib's isomorphism
  \(\mathbb A^n_R\cong\operatorname{Spec}R[X_j]\) (`AffineSpace.SpecIso`).
- `coefficientSpaceMap n f`, for a ring map \(f\colon R_1\to R_2\), is the map
  \(\mathbb A^n_{R_2}\to\mathbb A^n_{R_1}\) over
  \(\operatorname{Spec}f\) (`AffineSpace.map`).

## Results

Coordinates (for any \(R\)):

- `orbitMap_appTop_coord`: along a morphism \(y\colon Y\to G\), the \(j\)-th
  coordinate of the orbit morphism of the constant vector \(v\) is the
  \(j\)-th entry of \(\mathrm{leftMatrix}(\rho,y)\) applied to \(v\) pulled
  back to \(\Gamma(Y,\mathcal O_Y)\).
- `specMatrix_mulVec_eq_orbitMap_appTop`: for
  \(y\colon\operatorname{Spec}A\to G\) lying over a ring map
  \(f\colon R\to A\), the \(j\)-th entry of
  \(\mathrm{specMatrix}(\rho,y)\,f(v)\) is that coordinate read in \(A\).
- `constantCoefficientPoint_zero_appTop_coord`: the coordinates of the zero
  section vanish.
- `specMatrix_mulVec_eq_zero`: if \(\mathrm{specMatrix}(\rho,y)\,u=0\) then
  \(u=0\).
- `ΓSpecIso_SpecIso_inv_appTop_coord`,
  `ΓSpecIso_coefficientSpaceSpecIso_inv_appTop_coord`: the point of
  \(\mathbb A^n_R\) given by a ring map \(\theta\colon R[X_j]\to A\) has
  coordinates \(\theta(X_j)\).
- `coefficientSpace_hom_ext`: morphisms into \(\mathbb A^n_R\) are equal when
  they agree over \(\operatorname{Spec}R\) and on every coordinate.
- `coefficientSpaceSpecIso_inv_over`, `coefficientSpaceMap_over`,
  `coefficientSpaceMap_appTop_coord`: the structure maps of these
  isomorphisms and maps, and that `coefficientSpaceMap` pulls coordinates back
  to coordinates.

Descent of the closure condition:

- `orbit_mapsTo_baseChange`: for ring maps \(f_1\colon R_0\to R_1\),
  \(f_2\colon R_0\to R_2\) and \(f\colon R_1\to R_2\) with \(f\circ f_1=f_2\),
  the map \(\mathbb A^n_{R_2}\to\mathbb A^n_{R_1}\) sends the orbit of
  \(f_2(v)\) under \(\rho_{R_2}\) into the orbit of \(f_1(v)\) under
  \(\rho_{R_1}\).
- `constantCoefficientPoint_zero_map`: that map sends the zero section to the
  zero section.
- `zero_mem_closure_orbit_of_baseChange`: for fields \(L\to B\) under
  \(R_0\), if the closed point \(0\) of \(\mathbb A^n_B\) lies in the closure
  of the \(\rho_B\)-orbit of \(v\), then the closed point \(0\) of
  \(\mathbb A^n_L\) lies in the closure of the \(\rho_L\)-orbit of \(v\).

The arc:

- `exists_localField_point_of_mem_closure_orbit`: let \(L\) be a finite field,
  \(G\) a group scheme over \(L\) whose structure morphism is locally of finite
  type and quasi-compact, \(\rho\) a matrix representation and
  \(w\in L^n\setminus\{0\}\) such that the closed point \(0\) lies in the
  closure of the orbit of \(w\). Then there are a nonarchimedean local field
  \(F\), an \(L\)-algebra structure on \(\mathcal O_F\), and a morphism
  \(x\colon\operatorname{Spec}F\to G\) lying over
  \(\operatorname{Spec}F\to\operatorname{Spec}\mathcal O_F\to\operatorname{Spec}L\),
  such that every entry of \(\mathrm{specMatrix}(\rho,x)\,w\) is the image of
  an element of the maximal ideal of \(\mathcal O_F\).

## Proofs

The coordinate lemmas unfold the definitions of the orbit morphism and of
`constantCoefficientPoint` through the Library's `coefficientCoordinates_act`
and `coefficientCoordinates_constant`, and Mathlib's `AffineSpace` API
(`SpecIso_inv_appTop_coord`, `hom_ext`, `map_appTop_coord`), together with the
naturality of \(\Gamma(\operatorname{Spec}-)\cong\mathrm{id}\).
`specMatrix_mulVec_eq_zero` identifies `specMatrix` with the image of the
invertible `pointMatrix` under \(\Gamma(\operatorname{Spec}A)\cong A\).

For `orbit_mapsTo_baseChange`, let \(o_i\colon G_{R_i}\to\mathbb A^n_{R_i}\)
be the orbit morphisms and \(q\colon G_{R_2}\to G_{R_1}\) the map of base
changes induced by \(f\). Then
\(\mathrm{coefficientSpaceMap}(f)\circ o_2=o_1\circ q\), which
`coefficientSpace_hom_ext` checks over the base and coordinate by coordinate
with `orbitMap_appTop_coord` and `leftMatrix_baseChange`; so the image of a
point \(p\) of \(G_{R_2}\) lands on the image of \(q(p)\). The closure statement follows by
continuity of the coefficient-space map, with
`constantCoefficientPoint_zero_map` and the uniqueness of the point of
\(\operatorname{Spec}L\).

For the arc, put \(C=L[X_j]\), \(g=\iota\circ o\colon G\to\operatorname{Spec}C\)
with \(o\) the orbit morphism of \(w\) and \(\iota\) the isomorphism
`coefficientSpaceSpecIso`, and \(t\) the maximal ideal
\(\ker(\text{constant coefficient})=(X_j)\). The morphism \(g\) is locally of
finite type and quasi-compact because its composite with
\(\operatorname{Spec}C\to\operatorname{Spec}L\) is the structure morphism of
\(G\). The point \(t\) is the image of the zero section, so it lies in the
closure of the image of \(g\). It is not in the image: a preimage \(p\) would
give, through \(\operatorname{Spec}\kappa(p)\to G\), a vector
\(\mathrm{specMatrix}(\rho,y)\,w=0\) over the residue field, hence \(w=0\) by
`specMatrix_mulVec_eq_zero`. Then
`exists_localFieldArc_of_mem_closure_range` gives \(F\), a ring map
\(\varphi\colon C\to\mathcal O_F\) with \(\varphi^{-1}(\mathfrak m_F)=t\),
and \(x\colon\operatorname{Spec}F\to G\) with
\(g\circ x=\operatorname{Spec}(C\to\mathcal O_F\to F)\). The \(L\)-algebra
structure on \(\mathcal O_F\) is \(\varphi\) restricted to \(L\), and the
\(c\)-th entry of \(\mathrm{specMatrix}(\rho,x)\,w\) is the \(c\)-th
coordinate of \(o\circ x\), namely the image of \(\varphi(X_c)\in\mathfrak m_F\).
