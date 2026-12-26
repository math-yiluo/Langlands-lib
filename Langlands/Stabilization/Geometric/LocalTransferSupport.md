# Transfer near a semisimple fibre

`TransferParameters` gives a sufficient geometric condition for the local
support step in the auxiliary germ argument of Arthur, *A stable trace
formula III. Proof of the main theorems*, §3, (3.5)–(3.7). It is a derived
formulation using `LocalWeightedDatum` and the topology of `nearClasses`.
For the source parameter $p$ and stable parameter $q$, assume a continuous
map $d$ from stable to source parameters. On every regular pair in the norm
locus require $p(\gamma)=d(q(\bar\delta))$, with $\bar\delta$ the projection
of the point on the auxiliary extension. The existence of such a map for a
particular choice of parameters is an input.

## Localization on the quotient

`invariants` proves this equality at every index with nonzero coefficient in
the finite matching row. Indeed, `Factors.coeff` is a sum of singletons and
each representative belongs to the matching locus. Thus multiplication by
the indicator of a clopen set $U$ of source parameters commutes with test
transfer, with the indicator of $d^{-1}U$ on the stable side. `project` proves
this first on matching rows by `dualMap_eval`, then on the quotient using
`Factors.determines` with `stableLocal` and `strongDensity`. This last step
allows regular evaluations outside the locus of the matching formula.

## Support and limits

Suppose a source test vanishes as an orbital germ at $d(c)$. Cut it by a
clopen neighbourhood of $d(c)$ on which all the regular values vanish.
The cut is zero in the orbital quotient. By `project`, the transfer vanishes
after cutting by the inverse image, a neighbourhood of $c$. Taking dual
annihilators proves `geometricAt_map` for every distribution supported at
$c$. Taking sums over parameters in an inverse image of a neighbourhood
then gives `tendsto` for `nearClasses` at any set of stable parameters.

`tendsto_common` specializes to a singleton and composes with convergence of
regular evaluations. It supplies the support hypothesis for transferring a
singular representative to the auxiliary fibre when $d$ takes the auxiliary
centre to the given source centre. No equality of weighted integrals enters
this support calculation.
