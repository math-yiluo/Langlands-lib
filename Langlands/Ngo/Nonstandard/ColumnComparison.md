# Comparing cap actions one perverse column at a time

This is a derived step for the passage from the cap maps of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §7.4.7, to the specialization argument
of Proposition 7.7.4. We work with a finite sum of unshifted perverse
columns in the heart and a single auxiliary open immersion.

`HasColumnValues` tests the operator on a row by inserting one column at
a time. An input from column $i$ must give the insertion in column $i-1$
of the evaluated morphism, in the stated coordinates. This equality tests
all output columns, including the vanishing of the other components.

`IsColumnSum.realizes` applies `RealizesResiduePull.of_projections` to the
ordinary cohomology maps of the restricted column projections. Their
stalks compute the coordinates by `IsColumnSum.coordinates_apply`.
For each residue action on the auxiliary open, the hypothesis requires
one group element that represents it in every column simultaneously.

`HasIntermediateCaps.of_columnMaps` assumes this action comparison, the
intermediate extension, lisse and dimension hypotheses, compatible exterior
lifts, equivariance of the inclusions, support blocks and generic affine
vanishing. For each compatible special lift one family of morphisms between
successive columns must compute the generic diagonal and all special
diagonals on the inserted columns. `IsColumnSum.exists_end` sums this family
once in the heart. `IsColumnSum.coordinates_end` then evaluates the same
endomorphism by restriction followed by the generic stalk, and separately
by each special stalk. `HasIntermediateCaps.of_diagonal` supplies a linear
section of the special quotient and intermediate comparison for it. The
geometric identifications and the column morphisms are inputs here.
