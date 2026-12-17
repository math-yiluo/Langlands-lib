# Recovering cocharacter relations from characters

`Langlands.Ngo.Hitchin.cocharacterRelations` proves
[`ComponentRelationsStatement`](ComponentRelations.md). The two sets of
characters come from Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Proposition 4.10.3 (p. 72). Their inclusions give the algebraic step in
§5.5.2 and Lemma 5.5.3 (pp. 98–99). The proof works with arbitrary abelian
groups and an arbitrary assignment of subgroups $W_0(\kappa)$.

## Detecting nonzero elements

Let $K$ be algebraically closed of characteristic zero. For $0\ne c\in C$,
`exists_detecting_character` takes the cyclic subgroup $H=\mathbb Zc$
and writes its generator $g$ multiplicatively. Since $g\ne 1$, its order
in Lean differs from one. Choose a prime $p$ dividing this order. This
also works for infinite order, which `orderOf` represents by zero.

As $p$ is nonzero in $K$, there is a primitive $p$th root of unity in
$K^\times$. Its order divides that of $g$, so `monoidHomOfForallMemZpowers`
gives a character of $H$ sending $g$ to this root. The inclusion
$H\hookrightarrow C$ has trivial kernel, so the extension criterion of
[`Local.imageDual`](../Local/ImageDualProof.md) gives a character of $C$
with the same nontrivial value at $c$. The extension uses divisibility of
$K^\times$. Only $H$ and $C$ need to share a universe in this application.

For $q:M\to C$, every pullback $\chi\circ q$ is trivial on $\ker q$.
If $q(m)\ne 0$, the preceding construction gives $\chi$ with
$\chi(q(m))\ne 1$. Thus `annihilator_of_pullback` identifies the common
kernel with $\ker q$ without any surjectivity assumption.

## Varying inertia and monodromy

For a pair $(I,W)$, [`Local.coinvariantDualEquiv`](../Local/CoinvariantDual.md)
acts by precomposition with the projection $M\to M_W$. Its inverse gives
a preimage for every $W$-fixed character. Applying the common kernel
formula to this projection identifies `neutralRelations` with the
annihilator of the fixed characters.

If $(I_1,W_1)\le (I_2,W_2)$, the fixed equations for $W_2$ restrict to
those for $W_1$. The extra condition $I_2\le W_0(\kappa)$ implies
$I_1\le W_0(\kappa)$ by transitivity. Both sets of characters therefore
shrink. Taking simultaneous kernels reverses inclusion, so both relation
subgroups grow. At each pair, forgetting the extra condition gives the
inclusion of `componentDualPoints` into the fixed characters, hence
`neutralRelations` is contained in `componentRelations`.
