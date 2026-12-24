# Irreducible objects and recovery by the counit

For profinite groups and the closed product condition `Pair.IsProduct`,
`ind_irreducible` and `res_simple_or_zero` give the conclusions of
Crisp–Meir–Onn, Theorem 2.20(1–3), using the isomorphism $R I\cong 1$
of `Product`. Compare also Dat, Corollary 2.9(iii). All representations
are smooth over $\mathbb C$. Simplicity is irreducibility of the actual
representation and the zero alternative means that the underlying space
is a subsingleton.

The proof uses the following test. Suppose $X$ is nonzero and a functor
preserves the zero endomorphism and is injective on endomorphisms of $X$.
If its value on $X$ is simple then $X$ is simple. Indeed, any invariant
subspace has an equivariant projection by semisimplicity. Its image under
the functor is an idempotent on a simple object, hence zero or injective.
An injective idempotent is the identity. The original projection is thus
zero or the identity, so the subspace is zero or the full space.

For $M$ simple, evaluation at one shows that $I M$ is nonzero. Apply the
test with $R$, using `res_ext` and $R I M\cong M$. Conversely, for $N$
simple with $R N$ nonzero, $I R N$ is nonzero. The counit $I R N\to N$
is injective by the splitting in `Biadjunction`, hence also surjective by
simplicity. Thus $I R N$ is simple. Apply the test with $I$ to $R N$,
using naturality of $R I\cong 1$ for injectivity on endomorphisms.

`recoveryIso` uses the actual left counit and right unit as inverse maps.
It follows in `nontrivial_res_iff_ind` that a simple $N$ has nonzero
restriction exactly when it is isomorphic to the induction of a simple
$M$. The reverse implication uses $R I M\cong M$ again.
