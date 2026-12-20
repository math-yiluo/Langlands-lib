# Recovering the residual character and multiplying the extensions

`leviSignedTrace` proves the [product test statement](LeviSignedTrace.md).

1. The finite external tensor is admissible by `FiniteTensor.isAdmissible_external`.
   Its factors are irreducible with scalar commutant by admissible Schur, so
   `FiniteTensor.isIrreducible_external` gives irreducibility. Applying the
   binary external tensor results to the GL and residual factors proves the
   same properties for the actual inducing representation.
2. Restrict the given conjugation to the GL product by inclusion at residual
   entry one and projection to the first coordinate. `SignedLifts` and the
   involutions on GL points give composition by `SignedTensor.entry_add`.
   Thus the inverse is supplied by the inverse signed permutation and the
   iterate at the order of $w$ is the identity. The original lift gives
   continuity. `LeviFactors.gl_test_one` now uses invariant compact open
   subgroups and `exists_twistedDistribution_test_values` for this single
   irreducible representation, with intertwiner `U.signed w`, to choose
   $f$ with GL twisted trace one.
3. Fix $w,s$. By [`leviSigned`](LeviSignedActionProof.md) there are scalars
   $z_c$ with $E_{w,[s],c}=z_c(A_w\otimes 1)$. The changed extension is
   $z_c(A_w\otimes\pi_{0,c}(\epsilon))$ by `shifted_scalar`. Use
   `PairedExtension.twisted_tensor` and `twisted_translate` to evaluate
   each term on the chosen $f$ and the translated residual test. The two
   appearances of $\epsilon$ cancel, leaving $z_c\Theta_{\pi_{0,c}}(h)$.
4. On supported tests the assumed product identity and `TensorRelation.apply`
   identify the weighted sum, including the inverse component index, with
   the residual packet distribution at $s$. For a singleton match the
   relation comes from residual ECR2. For every other size, including zero,
   `ProductIdentity` supplies it. In the even orthogonal case commutation of shifted
   operators with the determinant partner equivalence gives
   $z_{c'}=(-1)^{\det s}z_c$ by comparison on a nonzero vector. Hence
   `PairedExtension.full_character` extends the identity to all tests.
5. The sum of Arthur weights on the fibre of $c$ is its positive cardinality
   times a nonzero character value, by constancy on that fibre. Thus
   `PairedExtension.recover` separates $c$ and yields $z_c=\chi_k([s])$.
   Surjectivity onto the full quotient gives every $a$. The remaining
   conclusions follow from `leviSigned`.

Only the fibre of the chosen class needs constant pairing in this argument.
All occurrences, with their Arthur weights, contribute to the trace before
separation. The product identity is the transfer input for arbitrary signed
permutations. The product calculation for one GL block in AGIKMS Lemma
6.3.1, pp. 106–107, motivates that input.
