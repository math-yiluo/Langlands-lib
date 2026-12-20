# Whittaker twist of the standard module

The deduction of Theorem 1.9.1 in AGIKMS, pp. 70–71, identifies the
upper arrow of Theorem 3.4.2 with the normalized operator on the standard
module by continuation from tempered data. `StandardWhittakerStatement`
states the implication for the normalized GL induction of irreducible
admissible tempered blocks with weakly decreasing real parameters. The
character is invariant under the field involution.

The local hypothesis `WhittakerAtZero` uses only the given permutation
and block identifications. At zero every twisted value must fix a nonzero
Whittaker functional. `HasTemperedComparison` packages the assertion that
this hypothesis follows from `IsLeviNormalized` for all such tempered
blocks of a given total rank. The local implication in this module only
requires the instance of `WhittakerAtZero` at hand.

For each actual twisted value $U$ at the ordered parameter, the conclusion
`IsWhittakerOperator` says that $U$ is involutive, a Whittaker twist exists,
and **every** Whittaker twist has operator $U$. Each such twist includes
a nonzero functional in its normalization. This identifies a linear
operator on the entire standard module even if the module is reducible.

The formulation separates the scalar at zero from its continuation. At
zero, the square is an ordinary endomorphism and fixing a nonzero
functional forces this scalar to be one. Compact transport along the
complex line and the sign criterion in `FlatWhittakerStatement` explain
why the normalization persists. Scalar endomorphisms and the Whittaker
line at the ordered parameter then give independence of the functional.
The module states the implication and leaves the tempered input explicit.
