# Composition of convergent intertwining integrals

The length-additive composition of standard intertwining operators is the
common-Levi composition formula of Waldspurger, *La formule de Plancherel
pour les groupes p-adiques*, §IV.1 (12), in the block permutation
coordinates of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*,
§I.1. The theorem `integralCocycle` proves
`IntegralCocycleStatement` when the three operators are given by
convergent weak integrals for the same self-dual field measure.

`intertwiningIntegral_coordinates` pulls each quotient integral back along
the inversion-coordinate map by the pushforward formula for Bochner
integrals. After evaluating at a
group element \(g\), the integrand is evaluated at \(w^{-1}ng\), where \(w\)
is the signed representative and \(n\) the matrix with the given inversion
coordinates. The tensor reindexing aligns the output with the original
inducing representation. Its pullback on smooth-dual tests is justified by
the continuous block reindexing of the Levis and the equivariance of the
tensor reindexing for the twisted block actions.

For a length-additive product \(\tau\sigma\), `CocycleWeyl` gives
\(w_{\tau\sigma}=w_\tau w_\sigma\). The measure-preserving map from
`CocycleHaar` sends the two successive radicals \(n_1,n_2\) to
\((w_\tau n_1 w_\tau^{-1})n_2\). These identities identify the evaluated
composite integrand with the pullback of the product-permutation integrand.
Convergence of the latter supplies scalar integrability on the product
space. The convergence hypotheses for the first two operators supply the
fiber and outer weak integrals. `SmoothWeakIntegral.HasIntegral.prod`
then identifies their iterated value with a weak product integral.
Uniqueness uses the separating smooth dual of the original Levi, whose
compact open subgroups are cofinal. The tensor reindexings compose by
`PiTensorProduct.reindex_trans`, so equality at every \(g\) gives equality
of intertwining maps.

For the identity permutation, `intertwiningIntegral_one` identifies any
convergent integral with the identity map. The representative and
radical matrix are both the identity, the tensor reindexing is reflexive,
and the product over the empty set of inversion coordinates has total
mass one. The weak integral of the resulting constant integrand is
therefore its value.

The field measure in the statement is sigma-finite by local compactness,
second countability and finiteness of Haar measure on compact sets.
Translation and negation preserve it by the additive Haar property and
regularity.
