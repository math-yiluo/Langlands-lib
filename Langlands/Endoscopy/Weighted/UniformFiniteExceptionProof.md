# Uniform exclusion of exceptional finite places

`Langlands.Endoscopy.Weighted.uniformFiniteException` proves
`UniformFiniteExceptionStatement` from `Langlands.Endoscopy.Weighted.FiniteExceptions`.
This is the arithmetic step that allows one choice of exceptional places
for a given finite family of local degree bounds and nonzero rational scales.
The companion page of `FiniteExceptions` explains the origin of these
conditions in the weighted fundamental lemma.

## Exact exceptional set

Write $p_v$ for `residuePrime v` and put $P=$ `excludedPrimes k N scales B`.
For any finite set $P$ of natural numbers, `finite_residuePrime_mem` shows
that $T=\{v:p_v\in P\}$ is finite. Indeed, each $p_v$ is prime and equals
`residueCharacteristic v` by `residueCharacteristic_eq_residuePrime`.
Thus $T$ lies in the union, over the primes $p\in P$, of the finite fibres
from `finite_setOf_residueCharacteristic_eq`. Restricting the union to
primes supplies the nonzero hypothesis for each fibre. The proof takes
$S=S_0\cup T$ itself, so the stated equivalence for membership holds in
both directions.

## Bounds and units outside the set

If $v\notin S$, then $p_v\notin P$. Since every prime at most the cutoff
belongs to $P$, we have
\[
 p_v>\max\{B,5,(\sup N)[k:\mathbf Q]+1\}.
\]
The theorem `localDegreeBound` gives $[k_v:\mathbf Q_{p_v}]\le[k:\mathbf Q]$.
For each $n\in N$, multiply this inequality by $n\le\sup N$ using
monotonicity in both factors. Adding one gives the required strict
inequality against $p_v$.
This uses no choice of a maximizing element of $N$ and also works when
$N$ is empty.

For a nonzero integer $z$, `valued_intCast_eq_one` computes the valuation
of its image in $k_v$ by restriction to $k$ and then to $\mathcal O_k$.
The multiplicative valuation is one precisely when the reduction of $z$
modulo the prime ideal of $v$ is nonzero. By the characteristic of this
quotient, vanishing would imply $p_v\mid |z|$, putting $p_v$ in the prime
support of $|z|$.

For every supplied $b$, its numerator is nonzero by the hypothesis on the
scales, and its denominator is positive. Their prime supports are included
in $P$. Hence both integers have valuation one at $v$. The proof of
`scaleUnit_of_avoids_support` uses the numerator-denominator identity and
multiplicativity to give the image of $b$ valuation one as well. It takes
that very image as an element of the completed integers and applies
`adicCompletionIntegers.isUnit_iff_valued_eq_one` to obtain a unit with
the required value.
