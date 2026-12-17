# The grading of the toral algebra

These lemmas supply the grading arguments used with `toralCoordinates` and the
Weyl invariant subalgebra. They follow from the linearity of both a change of
lattice basis and the Weyl action.

The map from the lattice to the symmetric algebra is ℤ-linear. Induction on the
span of a lattice basis puts every element of its image in degree one. The inverse
coordinate map takes a variable to the corresponding basis element, so a change of
coordinates and a Weyl group element each substitute linear forms for variables.
The homogeneous substitution lemma then preserves every degree. Applying this to
one monomial at a time shows that the action commutes with each homogeneous
projection. In particular each component of an invariant is invariant. Finally,
write a polynomial as a sum of its homogeneous components through its total degree.
Their images still lie in the same total degree filtration step.
