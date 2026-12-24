# Deleting one coordinate and simple intersections

Let $y$ be a family in an extension field $\Omega/k$.
`IndependentComplement k y` means that the coordinates are algebraically
independent over $k$ after deleting at most one of them. The condition
passes to any subfamily by `IndependentComplement.comp`. In particular,
when a coordinate outside the subfamily is deleted, the whole subfamily
is independent.

`IndependentComplement.avoids` excludes a common zero at $y$ of any two
relatively prime polynomials over $k$. For a fully independent family,
evaluation is injective and the two polynomials cannot both be zero.
Otherwise choose a coordinate $i$ to delete. Rename variables and use
the equivalence with $R[T]$, where $T$ is the variable at $i$ and $R$
is the polynomial ring in the remaining variables. Relative primality
is preserved under this equivalence. Evaluation embeds $R$ in $\Omega$.

The proof passes to $K=\operatorname{Frac}(R)$. A common divisor $d$ in
$K[T]$ is nonzero since at least one initial polynomial is nonzero.
Clear denominators and take the primitive part $b$ in $R[T]$. Its image
divides $d$ since a nonzero scalar is a unit over $K$. Gauss's lemma for
primitive divisors shows that $b$ divides both original polynomials over
$R$, so $b$ is a unit. Thus $d$ is a unit. In $K[T]$ relative primality
gives a Bézout identity. Extending the embedding of $R$ to $K$ and
substituting $y_i$ transports this identity to $\Omega$, excluding a
common zero.

For a squarefree polynomial $f$ over a perfect field of prime
characteristic, take $y$ to be the disjoint union of velocities $v$ and
values $x$ of a first jet. Use the equivalence between the polynomial
ring on this disjoint union and the iterated polynomial ring of
`FirstVariation.isRelPrime`. Evaluating the constant equation gives
$f(x)$, and evaluating the first variation gives
$\sum_i (\partial_i f)(x)v_i$. Thus under `IndependentComplement k y`,
`IndependentComplement.simple` shows that the latter is nonzero whenever
$f(x)=0$. This allows the loss of one independent coordinate when a point
on a curve is allowed to vary.
