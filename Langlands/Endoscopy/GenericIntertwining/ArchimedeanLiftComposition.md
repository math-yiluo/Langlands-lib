# Exact composites and independent regular domains

For lifts \(a:S\to P\) and \(b:P\to Q\), `MeromorphicFamily.composite`
uses the exact composite represented by \(\dot b\dot a\). The transported
representation and parameter are definitionally the successive transports.
The operator is \(B(a_*t)A(t)\) on the regular set
\(U_A\cap a_*^{-1}(U_B)\). Admissibility of the intermediate representation
allows `Tested.comp_meromorphic` to supply the meromorphic tests. This
construction uses no multiplication chart for the radicals.

`RegularOnImaginary.composite` composes the continuity statements and
pulls imaginary parameters through the real split map.
`SmoothHolomorphic.composite` gives the two factors independent parameters
in fixed smooth pictures. With a unitary inducing representation and the
second operator continuous on its regular set, a continuous functional
pulls back continuously through that operator and the flat transports.
Separate holomorphy and the diagonal form of Hartogs' theorem then prove
weak smooth holomorphy.

The direct lift need not coincide with the exact composite.
`SmoothHolomorphic.eq_of_dense` compares two such families by testing
their outputs at the group identity against the continuous dual of the
original coefficient space. Evaluation there is continuous and unchanged
by the final flat transport. Density in the intersection of the open
regular domains and uniqueness of limits give equality there. Surjectivity
of the initial flat transport and equivariance under translation give
equality on all smooth inputs at every group element.

`Composes.transfer` applies this comparison to the direct and composite
families after replacing each of the three meromorphic families by one
agreeing with it. It assumes regularity on imaginary parameters for all
six families, smooth holomorphy for the replacements, unitarity and
intermediate admissibility. The old common regular domain is dense.
On its intersection with the new one, specialization of each meromorphic
agreement gives the old product identity for the replacements. The dense
comparison extends it to the whole new common regular domain.
