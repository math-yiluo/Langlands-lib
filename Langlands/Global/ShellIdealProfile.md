# Ideal expansions of products of valuation functions

`Langlands.Global.IdealCount.ShellIdealProfileStatement` concerns a finite
family of number fields $K_i$. For each index $v$, choose a finite set
$p_{vi}$ of nonzero primes in each $K_i$. For each fixed $i$ the sets must
be pairwise disjoint as $v$ varies. The block `PrimeBlock` at $v$ consists
of the pairs $(i,\mathfrak p)$ with $\mathfrak p\in p_{vi}$. The block sizes
must have a common finite bound. A motivating example is to group the
primes of several extensions by the place below them.

On each block the weight `primeWeight` at a prime is its reciprocal absolute
norm. On a tuple of nonzero field elements, `primeOrders` records the
orders at these primes, truncated below at zero. The statement uses these
orders only on integral tuples, where they are the ordinary orders.

For a real function $H_v$ of the nonnegative integer orders in a block,
assume that its sum against `shellMass` converges to $m_v$ and that the
corresponding sums of $|H_v-1|$ are summable over $v$. The normalization
gives each local integral ring additive mass one. The conclusion supplies
a family of ideal boxes with real coefficients such that

* the sum of coefficients times box masses converges to $\prod_v m_v$,
* the sum on a rational torus tuple equals the product of $H_v$ evaluated
  at its orders if the tuple is integral, and zero otherwise.

This is the combination of the coordinatewise inclusion-exclusion in
`ValuationShellStatement` and the expansion over disjoint prime supports in
`EulerIdealProfileStatement`. Multiplying the prime powers realizes the
lower bounds on orders as ideal boxes, with the required masses by
multiplicativity of the ideal norm.
