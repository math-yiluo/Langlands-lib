# Ordinary local traces in a cuspidal compression

Fix a split-centre trivial cuspidal realization $S$, central character data
$\omega$ on the determinant norm one group, a central measure $\tau$, local
central measures $m_w$, local Haar measures $\mu_v$ at the finite places,
and averaged factors $F$ outside a finite set $Y$ of finite places.
`HasKPSourceFactor` specifies a common coefficient $c$ in the identity

$$
 \operatorname{tr} T_S =
 \left(\prod_{v\in Y}\operatorname{tr}\pi_v(a_v)\right)c.
$$

Here $T_S$ is the compression of an ordinary trace class cut operator to the
closure of $S$. Its central test uses $\omega,\tau$ and its full average has
a restricted product equal to $F$ off $Y$. At $v\in Y$ the factor is the
central average of $a_v$ with measure $m_v$ and the restriction of $\omega$.
The distributions on the right use $\mu_v$. The coefficient can depend on
the fixed data, including the complement at infinity.

`kpSourceAction.exists_factor` proves existence of $c$ for admissible
irreducible ordinary local components in the given completion coordinates,
with Haar measures as above. The following steps give the proof.

1. Choose any restricted family and central test with the prescribed
   complement and central data. If none exists, the identity holds vacuously.
2. `kpTraceLinear_fullProducts` uses `exists_kpTraceLinearProduct` and
   `IsLinearProduct.quotient` to realize all restricted families with this
   character and measure. The quotient map is continuous and surjective.
   Its composition with single-coordinate insertions gives continuous
   local characters. The local groups are unimodular and the centres are
   commutative, giving the required right invariances.
3. Apply `HasKPFullProducts.exists_indexed_factor` to `kpSourceAction`
   and the injection of $Y$ into all places, using `kpSourceAction.separates`
   at every selected place. For each cut, `kpSourceAction.traceValue`
   supplies the trace on the source. Equality of characters and measures
   identifies that trace value with one for the reference central data.

The factorization uses only the available cuts. It leaves nonvanishing of
$c$ and construction of specific cuts to separate arguments.
