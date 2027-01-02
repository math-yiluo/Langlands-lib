# Pure products on the repeated-block Levi

Let $T$ be a cuspidal realization on $\mathrm{GL}_{r+1}$ and let $D$
be a spectral presentation with irreducible admissible components. For
a section induced from $T$ and the dual of its contragredient,
`normalizedLeviRestriction` evaluates the section on the Levi embedding
and divides by the half-modulus character. This uses the compact argument
$1$ in the section condition.

`exists_mem_pureLeviSpan` gives a finite set $S$ containing the exceptional
set of $D$ such that this function on the full adelic Levi lies in
`pureLeviSpan D hD hS`. By `pureLeviSpan_exists_sum` this gives a formula

$$
\delta_P(z)^{-1/2}\varphi(\iota(z)) =
\sum_j c_j f_j(z_0) f'_j(z_1)
$$

at every $z$. Both cusp forms in every term are `poleEqualPureVector`s
for $D$ at $S$. Each `PureLeviInput` specifies the finite vectors on $S$
and a vector in every archimedean density model. The finite vectors
outside $S$ are the fixed reference vectors. `pureLeviSpan_mono` permits
further enlargement of $S$.

## Proof

Double contragredience identifies the second inducing realization with
$T$. The defining span condition of `IsSection` thus places the normalized
restriction in the span of products `leviCuspProduct T T x y`. The argument
uses `exists_mem_poleEqualPureSpan` first for $x$ and then for $y$,
retaining the finite places already chosen. Two span inductions show that
the product of vectors in these pure spans belongs to the span of pure
products, by linearity of each evaluation and distributivity in $\mathbb C$.

The same product lemma and `poleEqualPureSpan_mono` prove monotonicity
for the product span. In the section span induction, take a union of
finite sets at each addition. The support of a finitely supported
coefficient family in the resulting span gives the finite index type in
the displayed equality. These are consequences of the section definition
and the pure-vector decomposition, with no assumption on residual poles.
