# A finite-level proof of elliptic character completeness

`divisionEllipticCompleteness_of_orthogonality` derives
`DivisionEllipticCompletenessStatement` from `DivisionEllipticOrthogonalityStatement`.
Compactness of the central quotient follows from `DivisionDeterminantWindow`.
This is the finite-level character argument behind
the use of completeness in Deligne–Kazhdan–Vignéras, 1984, B.1.g, printed pp. 81–82
(`bdkv-1984-representations-local-field`).

The scalar character of the split representation agrees with the pullback of its smooth
unitary central character by evaluating the two scalar actions on a nonzero vector.
Transport the regular elliptic character to `Dˣ` and extend it by zero. Taking the diagonal
in elliptic orthogonality gives an integrable squared norm whose integral is the positive
total Haar mass. The transported character therefore has a nonzero value on the regular
locus. Use local constancy and the kernel of a locally constant unitary twist that makes the
scalar character have finite image to choose an open normal subgroup `U` whose coset at this
point has constant value. Compactness of the central quotient gives finite index of
`i(Fˣ)U` in `Dˣ`, where `i` is the scalar embedding.

The truncation to the central conjugacy saturation of that coset has a finite expansion
in bounded, locally constant traces of irreducible smooth division representations with
the prescribed scalar character. Pairing the original character with the truncation
restricts the diagonal product to the image of the saturation. Its real part is nonnegative
and positive on the image of the chosen coset, which is open and has positive Haar mass.
Each product with a trace in the expansion descends to the central quotient. It is Borel
by continuity on the regular locus and integrable by the diagonal bound and boundedness
of the trace. Linearity of the integral gives a trace with nonzero pairing. The corresponding
representation is finite-dimensional, so its trace gives the required local character
values.
