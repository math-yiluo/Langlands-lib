# The fixed-vector Fourier image from polynomial intertwining

This proves `UnramifiedUniformFixedVectorFourierImageReduction`. It is an algebraic approach to the fixed-space conclusion suggested by Silberger, *Introduction to Harmonic Analysis on Reductive p-adic Groups* (1979), §5.5.3, Theorem 5.5.3.2 and Lemma 5.5.3.4, printed pp. 347–349. The inputs are the Iwasawa decomposition, hyperspecial chamber properties, polynomial intertwining and the normalized Weyl groupoid.

## Representation-theoretic hypotheses

The proof uses the rational point realization as in `UnitaryScalarCommutantIrreducibleProof`. The Borel quotient is compact, and the unipotent radical is a limit of compact subgroups. The rational reductive group, the abelian torus and the radical are unimodular. The resulting formula for the modular character identifies the normalization needed for unitary induction. The character preserves the usual inner product on the complex line, so the induced representation is unitarizable. Admissibility follows from compactness of the quotient and continuity of the projection. Thus admissible unitary semisimplicity applies and the chosen fixed space is finite dimensional. The relative Weyl group is finite and acts faithfully on the coordinate lattice.

## From a commuting operator to the group algebra

The helper modules implement the following steps.

1. `UnramifiedFourierSections` identifies the fixed spaces across unitary parameters by restriction to the level. `UnramifiedFourierLaurent` supplies the Weyl action and the separating algebra of Laurent functions.
2. `UnramifiedFourierArrows` identifies the normalized groupoid maps with the polynomial family divided by the nonvanishing numerator. At the reference parameter their stabilizer maps agree with the given uniform self-intertwiners. Equivariant interpolation now extends the operator on fixed vectors to a Laurent family.
3. `UnramifiedFourierRows` realizes each evaluation of this family by the action of a common group algebra element followed by evaluation at the identity. Equivariance gives identities along every Weyl arrow. `UnramifiedFourierJacquetTest` detects the unipotent relations from these identities at free parameters using the dimension bound.
4. `UnramifiedFourierDescent` specializes the relations and uses semisimple density on a basis to obtain a single group algebra element realizing the desired operator. Surjectivity of the compact identification at the reference parameter gives the assertion on every fixed vector.
