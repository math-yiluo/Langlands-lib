# Assembly of the two families of signed comparisons

`Langlands.Endoscopy.CoTempered.MixedAllFactorsProof` proves
`mixedAllFactors : MixedAllFactorsStatement.{u,v,w,i,g,r,o,a,l,b,d}` from
`MixedAllFactors`. The argument follows the component comparison in the proof
of AGIKMS Lemma 4.4.4, allowing the mixed member on either side in §7.6(c).

## Constructing one factor

The predicate `Realized` asks for a factor, equality of its two parameter
groups, agreement of its duality and signs with `J`, and the prescribed scalar.
The lemma `realize` treats the two alternatives of `Input` separately. In both
cases `irrEquiv` transports the bijective duality across the group equality,
`irrEquiv_heq` gives pointwise agreement, and the sign is `J.sign`.

In the degree-zero case `zero_class` proves uniqueness of an Arthur class by
passing to representatives. Two matrix representations agree since an entry
would need an index in `Fin 0`. As in `PacketTable.Swap.phi_zero` from
`LocalPlaneSides`, this gives equality of parameters. The lemma `zero_key`
identifies the group indices first and then the keys. In `identity_value`,
substitution puts both packets at the same key. The duality fixes each label and
the signs are one. Expanding the two normalized sums leaves equal terms by
`Spectrum.realize_single`.

In the transfer case the change of key gives equality of the parameter groups.
Apply `MixedFactorComparisonStatement` with the twisted distribution of that
change. The matching hypothesis supplies a twisted test for every transported
connected test. The lemma `KeyChange.key` uses `TransportMatchingStatement`
to transport the pair and evaluate the signed twisted character. The identity
of the connected tests follows from `atKey_heq` and `cast_heq`.

## Assembling all labels

Use `realize` for each positive input and each negative input taking the same
route. In the remaining negative case use the specified co-tempered factor with
`MixedComparisonAssembly.negative_group` and `negative_dual_sign`. The lemma `assemble` chooses the
resulting factors at every label. Their group, duality and sign identities allow
`MixedComparisonStatement` to give the twist and commutation conditions.
`MixedComparison.comparison` constructs the comparison. The scalar equalities
are those of the chosen witnesses of `Realized`.
