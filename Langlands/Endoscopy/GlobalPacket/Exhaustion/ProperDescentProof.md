# Proof of the proper lifting criterion

Unpack `ProperDescent.Factors` and use the complementary tests given by
`ht.rest_mem` in both applications. The common dense span, continuity
and fibre hypotheses give `Descends` by `pureDescent`.

For each component $x$, compare the linear maps `opHere x` and
$\alpha$ times `endoHere` at the translated component. On the image of
the distinguished source space their equality follows from `Products`
and the local scalar relation. `LinearMap.eqOn_span'` and the spanning
hypothesis give equality on all distinguished tests. Apply `Products`
again to recover the relation for `R.main` there. Now `localBalance`
uses the given scalars and the same density and continuity to prove
`BalancedFactors`. Insert both conclusions and the unchanged regrouping
data into `LocalPacket.LiftedAt` with the given empty copy type.
