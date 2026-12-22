# Independence of a normalized term from the Levi presentation

This comparison serves the parabolic descent of Halleck-Dubé, §16.1 and
Lemma 16.14, equation (16.2.2). A single Levi subgroup can be presented by
different cocharacters. The calculation here isolates the effect of changing
the presentation on one weighted Lie orbital integral.

`RationalLie.cellPointsEquiv` sends an isomorphism of affine group schemes
over the local field to the corresponding continuous group isomorphism on
rational points. Suppose the isomorphism of cell Levis commutes with both
maps to the ambient group. Take two row entries above the same Lie element
and comparisons to the same ambient quotient measure, transported along the
equalities of the ambient representatives. `CellRow.term_eq_of_presentation`
gives equality of their normalized terms if the scalar Arthur weights agree
at points with the same ambient image.

The point isomorphism matches stabilizers and the inverse images of the
integral subgroup. Each Levi group measure gives its integral subgroup
mass one. For a stabilizer, `Comparison.unit_mass` multiplies the mass of
its integral subgroup by `orbitUnitMass`, the ambient quotient mass of
the image of the integral subgroup, and obtains one. This follows from
the pushforward in the comparison and the ambient quotient formula.
`unitQuotientEquiv_preserves` therefore identifies the quotient measures.

The differential sends the first Lie representative to the second by
injectivity of the second Levi inclusion on Lie algebras. The Lie
isomorphism preserves the discriminant. Both lattice indicators evaluate
the ambient unit test at the same adjoint translate. Equality of the
weights now gives equality of the integrands under the change of variables.
