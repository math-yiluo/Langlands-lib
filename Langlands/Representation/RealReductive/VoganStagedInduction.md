# Staged induction of an irreducible unitary coefficient

Let $P$ be a parabolic pair in a group of inner type. Assume that the
coefficient on its zero Levi is irreducible unitary and the exponent has
nonpositive real part on trace duals of positive roots. Then
`ParabolicPair.exists_isStagedInductionDecomposition` produces a finite
family of Harish-Chandra pair modules satisfying the staged decomposition
predicate of `Vogan.PrincipalSeries`. The construction uses induction by
stages as in Vogan, *Representations of Real Reductive Lie Groups* (1981),
Proposition 4.1.18, printed pp. 147–148, and the unitary stage of Definitions
4.2.1–4.2.2, printed pp. 149–151.

`VoganUnitaryStage.outerSeries` applies normalized induction with the outer
exponent to a representation of the outer zero Levi. Apply this operation
to the entire inner series and to each summand in its finite orthogonal
decomposition. The induced embeddings remain isometric, equivariant,
pairwise orthogonal and jointly surjective under summation. Compose them
with the inverse isometry given by induction in stages. This gives an
orthogonal decomposition of the direct induction. `isPairModuleDirectSum_induced`
passes to smooth compact-finite vectors, giving the required algebraic
direct sum. No irreducibility of the outer inductions is required.

The pair modules can be formed in any common universe containing the
algebra, group and coefficient universes. First transport the original
coefficient to a lifted Hilbert space. Unitarity is preserved by isometric
transport, and irreducibility follows by pulling back each closed invariant
subspace. Use `unitaryStageOfNonpositive_decomposition` with the lifted
coefficient. For both the direct and the inner induction the isometry back
to the original coefficient induces an isometry of normalized inductions,
which identifies the action on embedded smooth sections with translation.
Thus `isStagedInductionDecomposition_of_orthogonal` retains the original
coefficient in the statement even when its Hilbert space is small.
