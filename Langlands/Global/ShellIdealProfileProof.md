# Products of valuation functions on disjoint blocks of primes

`Langlands.Global.IdealCount.shellIdealProfile` proves
`ShellIdealProfileStatement` using `valuationShell` and `eulerIdealProfile`.

For an integral tuple $t$, choose a lift of each entry to its ring of
integers. At a prime $w$ the lift belongs to $w^n$ exactly when its valuation
is at most `WithZero.exp` of $-n$. This follows from
`HeightOneSpectrum.intValuation_le_pow_iff_mem` and compatibility of the
valuation with the embedding into the field. The valuation is nonzero and
at most one, so taking the negative logarithm gives an order in the natural
numbers. Thus membership is equivalent to the order being at least $n$.

For an exponent vector $e$ in one block, form in each field the ideal

$$J_i=\prod_{w\in p_{vi}} w^{e(i,w)}.$$

Distinct prime powers are coprime. Their product is their intersection,
so the tuple lies in this box exactly when its block of orders dominates
$e$. Its `boxMass` is `powerMass` for the block, by multiplicativity of the
absolute norm and the product formula for a dependent sum of finite types.
The disjointness hypothesis gives coprimality across blocks as well.

The norm of each prime is at least two. Apply `valuationShell` at every
block and attach the ideals just constructed to the resulting exponents.
The absolute mass of the correction at $v$ is bounded by $3^B$ times the
shell integral of $|H_v-1|$ for a common bound $B$ on the block sizes.
The correction masses therefore meet the summability assumptions of
`eulerIdealProfile`. At $v$ the local factor for the integral is
$1+(m_v-1)=m_v$, and the local factor on an integral tuple is
$1+(H_v-1)=H_v$ at its orders. The global expansion vanishes off integral
tuples as required.
