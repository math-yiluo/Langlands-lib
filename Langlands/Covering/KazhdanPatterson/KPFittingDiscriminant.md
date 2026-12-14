# Commuting multiplication and the trailing coefficient

For an endomorphism $T$ of a finite dimensional vector space $V$ over a field $F$,
`kpMovingDimension T` is $\dim V$ minus the order of vanishing at zero of the
characteristic polynomial $p_T$. This dimension enters the change of discriminant
for power maps when $T$ is an adjoint operator.

`kpFittingDiscriminant` takes an injective endomorphism $D$ commuting with $T$.
The order of vanishing is the same for $p_{DT}$ and $p_T$. The theorem supplies a
$D$-stable subspace $Q$ of dimension `kpMovingDimension T` on which the determinant
of $D$ multiplies the lowest nonzero coefficient of $p_T$ to give that of $p_{DT}$.

This is a linear algebra consequence of Mathlib's
`LinearMap.eventually_isCompl_ker_pow_range_pow`. For a sufficiently large positive
$n$, split $V$ into the kernel and image of $T^n$, with $Q$ the image. Commutation
makes both summands stable under $D$. Both $T$ and $DT$ are nilpotent on the
kernel and injective on the image. For each operator,
`IdempotentCentralizer.charpoly_eq_mul_of_isCompl` splits the characteristic
polynomial into a power of the variable and a factor with nonzero constant term.
The latter term is the signed determinant on $Q$. The signs agree because $Q$ is
the same for the two operators, so multiplicativity gives the formula.
