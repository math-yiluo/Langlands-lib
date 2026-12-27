# Absolute convergence on isotypic components

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.3, pp. 1231–1232, proposition and (1)–(4), sum absolute
integrals over the discrete representations. `IsotypicSeries.Statement`
gives a sufficient criterion at the level of the isotypic compressions
of X.5.1, pp. 1203–1206. It applies separately to each action in the
normalized discrete formula.

Fix a unitary action with measurable orbits, a `CountedDiscreteSpectrum`,
a normalized height datum and a slice. The action is trivial on the lifted
centre. Let $U$ be a unitary operator on its Hilbert space. For a closed
subspace $W$, `block` takes the operator trace on $W$ of the compression
of the normalized integrated test at frequency $p$ composed with $U$.
One can thus use the quotient twist or an individual proper return map.

Let $f_i$ be compact adelic tests invariant on the left by a common compact
open finite level. For every finite list of archimedean directions and
every nonnegative power of the corresponding `ellipticTest`, assume
summability over $i$ of the integrated slice frequency masses after
applying that power. This hypothesis concerns the partial height Fourier
transform of the differentiated tests.

For each isotypic part $j$, write $t_{j,i}(p)$ for `block` on that part
and put $r_j(p)=\sum_i t_{j,i}(p)$. Both families have integrable entries
and satisfy

$$\sum_{j,i}\int |t_{j,i}(p)|\,dp < \infty,\qquad
  \sum_j\int |r_j(p)|\,dp < \infty.$$

For every subset $s$ of the isotypic parts, summing $t_{j,i}(p)$ over
$j\in s$ gives the compressed trace on their closed span at every $i,p$.
On a single conull set of frequencies the double series is absolutely
summable and, for every $s$, the sum of $r_j(p)$ over $s$ equals the sum
over $i$ of these selected traces. This allows selection by infinitesimal
and outside Hecke characters after proving the absolute estimate. An
application to an almost compact test needs a compact decomposition with
the stated mass control.
