# Compact type expansion of weighted traces

`KTypeTraceStatement` connects `FiniteWeightedTraceStatement` to the
series in `WeightedBlockTraceStatement`. This is an intermediate result
for the extension of the weighted character from compact-finite tests
in Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§§2.7, 5.2 and 5.4. The operator formulation uses the Library's
`KFiniteDual` and `IsotypicBlockTrace` constructions.

Let \(V\) carry an admissible Hilbert representation of a real reductive
group and let \(F\) denote its finite vectors for the maximal compact
subgroup \(K\). The \(K\)-representation on \(F\) is semisimple, and the
isotypic projections \(p_i\) form a block family. Their ranges \(F_i\)
are finite dimensional. There are continuous linear maps
\(\ell_i:V\to F_i\) extending \(p_i\), with the two properties below.

* For every trace class \(U\) on \(V\), the traces of the diagonal
  blocks \(U_i=\ell_i U|_{F_i}\) sum to the operator trace of \(U\).
  `actionOnType` denotes this block.
* Let \(W:F\to F\) be \(K\)-equivariant. Suppose a bounded \(U\) on
  \(V\) has `HasFiniteWeightedTrace` with weight \(F\hookrightarrow V\)
  composed with \(W\) and value \(c\). Then
  \[
    c=\sum_i \operatorname{tr}_{F_i}(W_i U_i),\qquad
    W_i=p_i W|_{F_i}.
  \]
  `weightOnType` denotes \(W_i\). This formula applies to the
  integrated twisted operator on a left \(K\)-finite test even when
  that operator does not commute with \(K\).

Both sums use `HasSum` over the finite subsets of the type index.
Only the second formula involves a weight. It requires no bounded
extension of \(W\) to \(V\). The estimates for summing weighted blocks
of general smooth tests require additional input.
