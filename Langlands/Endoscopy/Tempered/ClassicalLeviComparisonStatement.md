# From the full Levi identity to the connected product formula

`ClassicalLeviComparisonStatement` computes the coefficient in the
character identity used by `ClassicalTransferStatement`. Its starting
point is the form of the full identity in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv
2410.13504v3, §1.10 p. 30, with unit source weights. The product
calculation is motivated by Lemma 6.3.1 pp. 106–107. The two component
indices occur separately in §1.6 pp. 22–23 and Remark D.2.2 p. 182.
The statement derives a conditional comparison from these conventions.

## Source and target

The connected Levi `P.M` has a measure preserving chart `β` onto an
open subgroup `N` of the full group `M`. The locally constant character
`χ` is one on `N` and minus one elsewhere. The full automorphism `θ₀`
is continuous of finite order, preserves `χ`, and induces `w.levi` in
the chart. The full source representations `ρ c` are admissible,
irreducible, pairwise inequivalent and permuted up to equivalence by
twisting with `χ`. Each has a given extension `A c` for `θ₀`.

The occurrences `c` come from the residual packet at `x`. A bijection
`e c` identifies the summands of its prescribed residual splitting
`Sᵣ c` with the summands of the restriction `R c` of `ρ c`. Each of
these latter summands is equivalent to the fixed class `π (tag c k)`.
The tags must cover the fixed classes. A repeated tag contributes once
for every occurrence, including multiplicities within a restriction.
Write $s_M$ for `idx`, the source index from the packet table.

In the chart `α`, the Levi action is coordinatewise. Source and target
orbital sums are given by `O` and `E₁` with common indices `Γ i`.
Each source factor test has a matching target test. Write $Q_i$ for
the target sum of characters of `τ i` with weights `q i`. The full
target distribution `T` factors on tensors with factors `F i`. Off
the distinguished slot `r`, extending a test by zero in its open chart
and applying `F i` gives $t_i Q_i$ for a positive integer $t_i$.
At `r` the two distributions are specified separately by the ordered
positive and negative packets of `D.E x s`, using `pairExtension`.
Here $Q_r$ uses `packetAtZero`, the extended test for `F r` uses
`barePacketAtZero`, and $t_r$ is the product of the two packet indices.

## Matching and conclusion

Full matching means equality of the linear forms `A₀ ξ` and `D₀ ξ`
for all `ξ`. Each `A₀ ξ` depends only on restriction to `N`. On
extended product tests the two forms are given by applying the same
linear functional `Λ ξ` to the respective product orbital sums, with
an extra scalar $u$ on the source. For every full match the sum of
the twisted characters of the `A c` equals `T` on the target test.

The conclusion gives a transport `C d` from `w.act (π d)` to `π d`
for each fixed class. For **every** intertwiner $p$ from that class
into `R c` it satisfies $p C_d = A_c p$. On every connected product
match $(f,g)$ the sum of its twisted characters at `pull f` over all
$(c,k)$, divided by $s_M$, equals

$$
\frac{u\prod_i t_i}{s_M}
\sum_a \left(\prod_i q_i(a_i)\right)
\Theta_{\boxtimes_i \tau_{i,a_i}}(g).
$$

The target Haar measure is `Measure.pi κ`. The coefficient can be
replaced by one if $u\prod_i t_i=s_M$. For a nonempty source packet
this equality is also necessary for the unit identity with these
transports. The geometric formulas for the full linear forms, the
scaling and the representation charts are inputs to this comparison.
