# Normalization of the dual Levi center coefficient

`Langlands.Endoscopy.Nonstandard.DualCenterData.coefficient` proves
`CoefficientStatement D N` in the [simple coroot model](DualCenterCoefficient.md).
Let $U=\Omega\setminus L$ be the set of orbits omitted from the Levi.
Its cardinality $r$ is `D.rank`. The normalized kernel order is
$\prod_{u\in U} b_u$ for every clearing.

To prove this, `normalized` takes an arbitrary clearing `P` with multiplier
$n$ and powers $k_u$. The [kernel formula](DualCenterKernelProof.md)
`(kernel D P).2.2` counts one factor $k_u$ for each $u\in U$. Applying
`Nat.cast_prod` and then `P.eq_mul` gives the following calculation in
$\mathbb Q$.

$$
 |\ker\widehat j_n|
   =\prod_{u\in U} k_u
   =\prod_{u\in U}(n b_u)
   =n^r\prod_{u\in U} b_u.
$$

The last equality splits the product and evaluates the constant product
of $n$ over $U$. Since `P.pos` gives $n>0$, the factor $n^r$ is nonzero.
Multiplication on the left by $(n^r)^{-1}$ as in `Clearing.coefficient`
therefore cancels it by `inv_mul_cancel_left₀`. This includes $U=\varnothing$,
when $r=0$ and the coefficient is one. Applying `normalized` to `N` and
any `N'` identifies their coefficients with the same product, proving
independence without a divisibility assumption on the two multipliers.

Mœglin and Waldspurger define the coefficient as $n^{-a_{M_2}}|\ker\widehat j_n|$
and compare $n$ with its multiples in *Stabilisation de la formule des traces
tordue*, vol. 1, III.6.4, p. 384 (`moeglin-waldspurger-2016-twisted-stabilization-1`,
SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
Here $r$ models $a_{M_2}$, and the product calculation uses only the scales
on the simple coroot orbits.
