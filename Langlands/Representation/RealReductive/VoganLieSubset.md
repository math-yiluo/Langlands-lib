# Descent by a subset of the complementary weights

Let $S$ be a symmetric weight basis and $Y$ real-regular for the smaller
algebra $Q$, with $X$ in the closed chamber specified by $Y$. Suppose a
permutation of the finite set of right indices negates their weights $w_i$.
Write $\rho_c=B.\mathrm{rho}(Y)$ and set

$$
q(X)=\tfrac12\sum_i\max(\operatorname{Re}w_i(X),0).
$$

`shifted_subset` concerns a highest weight $\mu$ for $Y$ under restriction
along an injective $j:Q\to L$. It uses the hypotheses of
`OppositeFlag.shifted_highest` on finite dimensional Lie algebras, a
locally finite restriction with compatible unitary form, and an ambient
central character with imaginary parameter on the derived algebra. The
ambient algebra has central radical, $jX$ is in its derived algebra, and
all weights of $S$ take real values at $X$.

If $q(X)<\operatorname{Re}(\mu+\rho_c)(X)$, there are a nonempty set $T$
of right indices strictly negative at $X$, a highest weight $\mu'$ for
$Y$, and a root reflection group element $s$ of $Q$ such that

$$
s(\mu'+\rho_c)=\mu+\rho_c+\sum_{i\in T}w_i.
$$

For the proof, the left half positive sum at $X$ is
$\operatorname{Re}\rho_c(X)$ by chamber compatibility, including on walls.
The list of quotient characters from `VoganLieOpposite` evaluates in real
part to $-2q(X)$ by the negating permutation. Splitting the full adjoint
basis into its two blocks now gives `grading_evaluation`. The quantity
in the nonvanishing condition for `shifted_highest` is exactly
$\operatorname{Re}(\mu+\rho_c)(X)-q(X)$. Apply that theorem to the
constructed flag. Lift the resulting nonempty sublist of weights to a
sublist of the distinct indices and take its underlying finite set. This
retains repetitions of weights contributed by different basis vectors.

This is an internal specialization of the highest weight alternative in
`VoganLieDescent`.
