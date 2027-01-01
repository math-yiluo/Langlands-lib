# The initial scalar equation with splitting on induction support

`initialBranchOnSupport` proves
[`InitialBranchOnSupportStatement`](InitialBranchOnSupport.md) on the
specified Jacquet table. It combines the parameter and character
calculations in AGIKMS, Lemma 7.2.2 and §7.3, pp. 122–124 and 126–129.

`initialBounded` gives the preceding derivative rules from the separated
spectra and segment data. In particular `T.Previous` holds before imposing
almost supercuspidality. The unitary part gives pair restriction on the
given lines. With absence from `first_zero_of_transfer` and the assumed
models, this supplies the inputs to `initialPacking`. The MVW comparison,
segment moves and Jacquet projection give the other inputs. In the almost
supercuspidal case `initialLanglands` gives the operators, standard data
at dual codes and opposite embeddings.

At zero, the unitary calculation gives the highest derivative and pair
restriction. The lemma `coeff` evaluates commutation through the inverse
permutation on basis vectors to compare the multiplicities. At gaps, the
proof inverts the commutation for induction and passes the supported
rank-one rule directly to [`InitialOnSupport.Lines`](Initial/SupportedSign.md).
`initialTableReduced` uses the almost supercuspidal hypothesis with the
negative Jacquet expansions on the given parabolics and the even
preceding derivative rule.

The action on codes identifies the inducing row. The standard module
there gives the inducing segments and residual code. Exclusion of bad
blocks at tempered presentations and injectivity of the codes identify
the residual key. The [parameter calculation](Initial/SupportedFactors.md)
then supplies the factor data. `checkWithFactors` combines the tensor,
gamma and lambda identities with the Weil spectrum calculation and
oddness of lengths on lines containing one. It handles opposite type by
`checkScalar`. For good type, the code action also identifies the marked
ambient row and its standard data. The [character calculation](Initial/SupportedSign.md)
supplies the remaining equality of signs. The scalar equation remains
conditional on the stated packet, Jacquet and field data.
