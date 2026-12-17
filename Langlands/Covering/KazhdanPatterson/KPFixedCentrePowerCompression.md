# Power trace sums for an isolated cuspidal compression

The last argument of `HasPowerCompression` selects the condition at infinity in `HasMatchingTensor`. The argument defaults to pointwise matching. `exists_powerCompressionOfKind` also allows orbital matching, since the isolated trace identity holds in either case. Its pointwise specialization is `exists_powerCompression`.

Fix a finite set $Y$ of finite places, a cuspidal source $R$ trivial on the
split centre, a sector expansion $X$ for the full covered central character,
and local models $\pi_{j,v}$ for its summands. Fix the averaged covered factors
outside $Y$, including at every infinite place. Hold the central measures and
the measures for the local character distributions fixed as well.

`KPTraceCoverData.HasPowerCompression` describes the following identity for
matching tensors with product cuts $A,T$ that realize the local power trace
relations for tests $f_v$ and multipliers $a_v,b_v$ on $Y$. The $b_v$ must
be nonzero. Write $J$ for the summands of $X$ satisfying `LiftsOutside` for
$R$ outside $Y$. With $A_R$ the compression of $A$ to the closure of $R$,

$$
\sum_{j\in J} \left(\prod_{v\in Y}\operatorname{tr}\pi_{j,v}(f_v)\right)d_j
 = \frac{\operatorname{tr} A_R}{\prod_{v\in Y} b_v}.
$$

The sum is a `HasSum` over $X$ with zero terms off $J$. The same $d$ works
for every such realization with the specified complement. The hypotheses
include the Haar condition on the ordinary central measure of the cut test
and a prescribed central measure on the covered side.

`exists_powerCompressionOfKind` derives these coefficients from `exists_powerSum`
under its model and measure hypotheses. It assumes rank at least two,
spherical orbital transfer, the specified pushforward of Haar measure,
compatibility of the two central characters, a nonzero finite invariant
quotient measure, the sector expansion and tame targets outside $Y$.
`HasEllipticMatchingFactors.isolatedTrace` applies with both finite sets
equal to $Y$. The product cuts give the two factorizations, the operators and
the trace class condition on $T$. The resulting sector weights and selected
sum are the inputs to `HasPowerSum`. Nonvanishing of the finite product of
$b_v$ allows division. This argument neither constructs the product cuts
nor asserts that any coefficient is nonzero.
