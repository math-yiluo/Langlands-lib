# Principal Xu compatibility for the local packet system

`LocalSystem.principalCompatibility` proves
[`PrincipalCompatibilityStatement`](LocalPrincipalCompatibility.md).
Fix a co-tempered key $x$ within the degree bound of the Aubert family
$U$. The GL comparison $Y$ uses the swap of `U.source x h c`. Both
`Y.transport.inputTrace` and `Y.cuts` are therefore evaluated in the
coordinates at $x$. The proof uses one set of
[principal data](LocalPrincipalData.md) $A$ for both parabolic comparisons.

## The two comparisons

`principalCompatibility_of_inputs` first constructs `A.Jacquet`.
[Principal coset descent](LocalPrincipalCosetsProof.md) turns
`A.CosetDescent` into eventual matching of the lifted Levi tests on
every row of `A.rows`. The hypothesis `PresentsRows` is definitionally
`A.Presents`, so [deepLifts](LocalPrincipalLiftsProof.md) gives ambient
matching and the two eventual trace identities on the same lifts.
[principalJacquet](LocalPrincipalJacquetProof.md) recovers the identity
at translation exponent zero. For any finite virtual character $v$
representing the input trace on all matching pairs, this gives the
normalized Jacquet comparison on matching Levi tests at every
reflection-stable cut.

For `A.Induction`, [principalGeometricInduction](LocalPrincipalGeometricInductionProof.md)
uses second countability of the connected classical group, involutivity
of the GL twist, unimodularity of the standard ordinary radicals,
`A.FactorDescent` and the same presentation by rows. This comparison
applies the Jacquet identity to matching constant terms. It expresses
the unsigned twisted induction term at each stable cut as a sum of
ordinary induced Jacquet characters over the relevant Weyl labels.

## The signed sums

The helper passes both comparisons and `A.Normalized U.J` to
[principalReduction](LocalPrincipalReductionProof.md) with the original
$U,x,Y,A$. For a matching pair $(f,t)$ write $G=x.G$ and let $F(q)$
be `termSum` for `A.ordinary q` evaluated on $v$ and the restriction of
$t$ to the identity subgroup. The reduction gives

$$
 Y.\mathrm{cuts}(f)
 =\sum_{s=\mathrm{reflect}(s)}(-1)^{\mathrm{rank}(s)}
    \sum_{b\in\mathrm{weyl}(G,s)}F(\mathrm{project}(G,s,b))
 =\sum_{q\in\mathrm{standard}(G)}(-1)^{\mathrm{splitRank}(G,q)}F(q).
$$

The [sign identity](LocalPrincipalSignsProof.md) in the second equality
counts each Weyl label even when projections coincide. The given
normalization, extended linearly over the finite support of $v$, identifies
the last sum with the neutral-component value of the dual of $v$ under
`U.J` at $t$. This is precisely
[`Transfers.PrincipalAubert`](LocalAubertTransfer.md) for the stated
input and output distributions.

`principalCompatibility` supplies the five results above to the helper.
The geometric data and the normalization of the classical duality remain
hypotheses. Transport of matching pairs to the original key is a separate
input to `AubertFamily.principal_of_aubert`.
