# Complex structures for bilinear isometry groups

The entry equation of `ClassicalForm.FormLie` is complex linear whenever the
automorphism on the field is the identity. `FormLie.complex_smul_mem` factors
the scalar out of that equation. In `FormLie.complexStructure`, multiplication
by \(i\) therefore acts on the real Lie algebra. Its square is minus the
identity, the matrix commutator commutes with multiplication by this scalar
in either argument, and conjugate transpose changes the sign of \(i\).
These give the identities of `CompatibleComplexStructure`.

`bcComplexStructure` and `bcComplex_smul_mem` specialize this calculation
to the `bcLie` models for complex symplectic and odd special orthogonal
groups. The formulas use the bilinear form in the Lie equation and conjugate
transpose for the positive dagger.
