# Realizing elliptic Weyl twists from normalizer cocycles

`WeylTwistRealizationReductionStatement` asserts that
[`WeylTwistRealizationStatement`](WeylTwistRealization.md) follows from two
statements:

- [`NormalizerCocycleLiftStatement`](NormalizerCocycleLift.md): for a
  connected reductive group over a nonarchimedean local field and a maximal
  torus $U$, every elliptic Weyl twist of the Galois action on $X_*(U_K)$ is
  the action $\sigma\mapsto\operatorname{Int}(n(\sigma))\circ\sigma$ of a
  locally constant $1$-cocycle $n$ with values in the normalizer of $U_K$;
- [`NormalizerCocycleRealizationStatement`](NormalizerCocycleRealization.md):
  for a connected reductive group $G$ over a nonarchimedean local field and a
  `Choice` `a` with simply connected cover $G_{\mathrm{sc}}$ and inverse image
  torus $U$, the Galois action on $X_*(U_K)$ twisted by such a normalizer
  cocycle in $G_{\mathrm{sc}}$ is, up to a linear isomorphism, the Galois
  action on the cocharacters of the inverse image torus of another `Choice`.

This is the standard route recalled on the page of
`WeylTwistRealizationStatement`: the first statement is the vanishing of the
lifting obstruction in $H^2$ of an anisotropic torus (Tate–Nakayama), the
second the vanishing of $H^1$ of a simply connected group over a
nonarchimedean local field (Kneser, Bruhat–Tits). The implication itself is
formal. For a quasi-split $G$, any `Choice` `a` works: apply the first
statement to the simply connected cover with the inverse image torus, then
the second to the resulting cocycle, and read the conclusion at
$\sigma^{-1}$.

This file states the implication and does not prove it.
