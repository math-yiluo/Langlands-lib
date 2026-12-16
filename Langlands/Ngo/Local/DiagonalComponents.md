# Geometric components of a diagonalizable group

`DiagonalComponentsStatement` gives the functorial component description
needed for the first arrow of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Proposition 3.9.7, p. 53. It applies both to the centre and to
the fixed torus, with character groups respectively the quotient by the
root lattice and the coinvariants under inertia.

For a finitely generated abelian group $M$ and an algebraically closed
field $K$, the diagonalizable group with character group $M$ has
underlying space $\operatorname{Spec}K[M]$. Its connected components
are canonically in bijection with the group

$$\operatorname{Hom}(M_{\mathrm{tors}},K^\times),$$

called `DiagonalComponents K M`. The bijection is characterized on points
by sending the component of the evaluation ideal of $\chi$ to the
restriction of $\chi$ to torsion. The restriction homomorphism
`diagonalComponentProjection` is surjective, so the group on the right
models the group law induced by multiplication of points.

For $f:N\to M$ between finitely generated abelian groups, the map on
spectra induced by $K[N]\to K[M]$ corresponds under these bijections
to precomposition with $f$ on torsion, `diagonalComponentMap K f`.
The compatibility is stated on all prime ideals and requires no
smoothness of either group.

This is the component form of the neutral-point test in
`FixedTorusComponents`. Translation gives equality of components, and
finite type over an algebraically closed field supplies a rational point
in every component.
