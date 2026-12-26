# Proof of the split rank-one specialization

`sl2LeviExpansion` proves `SL2LeviExpansionStatement` in
`Langlands.Stabilization.Geometric.SL2LeviExpansion`. It applies
`geometricLeviExpansion`, which proves `GeometricLeviExpansionStatement`
(Theorem 10.1 of James Arthur, *A stable trace formula I. General
expansions*, §10, (10.3) and (10.4), pp. 131–136), and
`sl2IdentityOrbit`, which proves `SL2IdentityOrbitStatement`, to the
diagonal torus of split \(SL_2\).

Fix `D : SL2LeviData X`, a geometric trace \(T\) and a test \(f\) with
`X.Inputs T f`. Write \(j\) for `D.j`, the only proper Levi, \(W\) for
`sl2DiagonalWeyl F` and \(P\) for `SplitIdentity.pair W`.

## The Weyl ratio

`sl2IdentityOrbit` gives \(|W| = 2\), a `Finite` instance on \(W\), one
label in each of `P.Left` and `P.Right`, the ratio
`P.ambient.ratio = 1/2`, the value one for each of the group, Levi and
extension coefficients of \(P\), and the two orbit sums. By definition
`X.ratio j` is the ratio of the Weyl action `X.weyl j`, which
`D.action` identifies with `SplitIdentity.weyl W`, the ambient action
of \(P\). Hence `X.ratio j = 1/2`.

## The torus identity

At \(j\), the hypothesis `WeightedInputs` in `X.Inputs` supplies the
premises of the third part of `leviWeightedTerms` for the Levi list
`X.inner j` and the weighted values `fun x => X.I j x f`. Its fourth
conclusion writes `endoscopicWeighted`, which is `D.orbital f`, as the
sum of `properWeighted` over the proper pairs of the torus plus, when
the torus is quasi-split, the identity term `identityWeighted`. The
private lemma `torus_identity` uses two facts. The torus has no proper
data (`D.noProper`), so the sum runs over an empty type and vanishes.
The torus is quasi-split because \(G\) is (`X.quasiSplit` applied to
`D.quasiSplit`). What remains is `identityWeighted`, which is
`D.transferred f`. So `D.orbital f = D.transferred f`.

## The two expansions

The second part of `geometricLeviExpansion`, applied to `X`, \(T\) and
\(f\), gives (10.3) in the form
`T.endoscopicDifference f = X.endoscopicSum f` and, for quasi-split
\(G\), (10.4) in the form `T.residualDifference h f = X.stableSum f`.
Every index of the Levi list equals \(j\) (`D.unique`), so
`finsum_eq_single` reduces `X.endoscopicSum f` to
`X.ratio j * D.orbital f`, that is `(1/2) * D.orbital f`.

The private lemma `only_identity` treats `X.stableSum f` in the same
way. It reduces the sum to the term at \(j\). The row sum
`LeviRows.evaluate` of `X.rows f j` runs over the proper data of the
torus and the identity datum. The proper data form an empty type and
the identity datum has weight one in `datumRows`, so the row sum is the
identity-datum sum `D.stable f`. Thus
`T.residualDifference D.quasiSplit f = (1/2) * D.stable f`. The local
stability hypothesis `StableLocal` of Theorem 10.1 is not used.

## The identity pair

The clauses on the counts and coefficients of \(P\) are those of
`sl2IdentityOrbit`. Its last clause evaluates the two orbit sums at
every scalar \(z\); take \(z\) to be `D.stable f`. The left sum is then
`(1/2) * D.stable f`, which is the residual difference by the stable
expansion. The right sum minus `P.ambient.ratio * z` is zero. Rewriting
`P.ambient.ratio` as \(1/2\), and then `(1/2) * D.stable f` as the
residual difference, gives the last numerical clause.

## Equality of the torus expressions

Assume finally that `T.lowerValue e g = A.C.lowerForm orbital e g`
whenever \(g\) matches \(f\) at the proper auxiliary datum \(e\). The
private lemma `equal_gaps` takes the matched tests \(g\) supplied by
`X.Inputs`. The matched-test part of `geometricTrace`, which proves
`GeometricTraceStatement`, writes the difference (10.6),
`T.difference f`, as the weighted sum over \(e\) of
`T.lowerValue e (g e) - A.C.lowerForm orbital e (g e)`. Every term
vanishes under the assumption. As \(G\) is quasi-split,
`T.difference f` is
`T.endoscopicDifference f - T.residualDifference D.quasiSplit f`, so
the two differences are equal. Substituting the two expansions and the
torus identity gives `(1/2) * D.transferred f = (1/2) * D.stable f`.
Cancelling the nonzero factor \(1/2\) gives
`D.transferred f = D.stable f`.
