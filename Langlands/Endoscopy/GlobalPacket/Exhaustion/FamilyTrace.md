# Weighted packet traces for a compatible family

Fix a parameter $\psi$ and a simple family $J$ with trace-class
compressions at its radius and class. `FamilyTraceStatement` assumes
`J.Balance` at $\psi$ and `Assembled` at every simple site. For any
ambient test $f$ and any matching family $Y$ of symmetric representatives,
it gives one unconditionally convergent series

$$
 \sum_{(j,i)} \iota_j\,\operatorname{tr}(\pi_{j,\psi,i}(Y_j))
   = \Phi.\mathrm{form}(\mathrm{id},A,\psi)(f)
       - J.\mathrm{corrections}(\psi,ht,Y).
$$

Here $j$ runs through the simple sites and $i$ through `OccurrenceModel.Index`
at that site for $\psi$. Thus the sum retains every prescribed copy of each
restricted occurrence whose product of local characters equals the supplied
sign. `FamilyTrace.term` uses the given site weight once. Only the family
of representatives has finite support by definition. The occurrence index
can be infinite.

This is a consequence of `HeckeSystem.SimpleFamily.Balance` and the
packet trace part of `Assembled`. The correction from `HeckeParameterForms`
keeps the stable term at a product datum and the stable term less the
actual discrete compression trace at a simple site. The statement gives
no vanishing assertion for this correction. At a simple site the separate
`SpectralExpansion.AtParameter` comparison describes it by the proper
Levi and proper endoscopic terms on matching level tests.

The application is to Arthur, *The Endoscopic Classification of
Representations*, §1.5, pp. 45–46, Theorem 1.5.2 and (1.5.3)–(1.5.5),
and Mok, arXiv:1206.0882v5, pp. 34–35, Theorem 2.5.2 and (2.5.1)–(2.5.8).
The weighted family sum is an internal comparison. It takes the sign,
localization and copy data from the supplied site models and uses only
their symmetric actions. It presupposes the site comparisons and does
not by itself identify the source packets or establish exhaustion.
