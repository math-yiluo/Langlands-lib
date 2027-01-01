# Rational toral descent

`facetToralDescent` applies `facetToralDescentKP` to two depth-zero lattice
comparisons. The theorem `facetTameOrbitLattice` places the lattice of a Galois-fixed
point over a finite tame splitting field inside the given geometric
bound. Tame descent expresses that point as the image of a translate
$g\cdot x$ of a point in the distinguished ground-field apartment.

At the image of $x$, `facetTameToralLattice` gives a single rational
element $m$ whose inverse adjoint action puts all integral cocharacter
tangents in the geometric image of the lattice. Equivariance transports
those vectors to the fixed point by $g$. The resulting adjoint action
is that of $g m^{-1}$, so the rational element in the conclusion is
$m g^{-1}$. The integral span argument in `FacetToralDescentKP` extends
the bound from cocharacter tangents to all integral geometric toral
vectors.
