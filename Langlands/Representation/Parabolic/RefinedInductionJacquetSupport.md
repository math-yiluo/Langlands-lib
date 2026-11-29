# Constituent support of normalized induction after Jacquet on a Levi

Let \(F\) be a finite extension of \(\mathbf Q_p\) with supplied local-field
topological data. Fix a positive-rank standard Levi and two of its block
refinements. Let a smooth irreducible complex representation of the Levi
occur as a subquotient of the external tensor of normalized block inductions
from finite-length quasicuspidal representations on the first refinement.
`RefinedInductionJacquetSupportStatement` says that every irreducible
subquotient of its normalized Jacquet module for the second refinement,
normalized-induced back to the coarse Levi, occurs in that same tensor.
The smooth carriers lie in the maximum of the field universe and an
independent universe parameter.

`refinedInductionJacquet_constituentSupport` factors the starting
representation and the resulting irreducible constituent into block tensors
using admissibility and finite tensor factorization. The composite comparison
identifies the normalized refined composite with the tensor of the block
composites. `isSubquotient_smooth_factor_of_external` extracts the two
occurrences in each block. The single-group constituent support theorem then
gives an occurrence in the original block induction. The tensor of these
occurrences gives the required subquotient of the original induction.

The result applies the support consequence of the geometric lemma in
Bernstein–Zelevinsky, *Induced representations of reductive p-adic groups I*
(1977), §§2.11–2.13 (printed pp. 448–449), within each block. In Rogawski,
*Trace Paley–Wiener theorem in the twisted case* (1988), §11, proof of
Proposition 11.2 (printed p. 229), the corresponding support property is
used in the discrete part of the trace realization argument.
