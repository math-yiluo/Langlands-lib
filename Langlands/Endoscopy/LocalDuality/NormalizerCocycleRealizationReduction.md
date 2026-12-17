# Reducing the realization of normalizer cocycles to the preimage torus centralizer

`NormalizerCocycleRealizationReductionStatement` asserts the implication

`PreimageTorusCentralizerStatement → NormalizerCocycleRealizationStatement`

(in one universe `u`), between

- [`PreimageTorusCentralizerStatement`](../../GroupScheme/AlgebraicFundamentalGroupPreimageCentralizer.md):
  for a connected reductive group $G$ over a field and a `Choice` `a` of
  maximal torus $T$ and simply connected derived cover $G_{\mathrm{sc}}$, the
  centralizer in $G$ of the image of the inverse image torus $U$ of $T$ is
  $T$; and
- [`NormalizerCocycleRealizationStatement`](NormalizerCocycleRealization.md):
  over a nonarchimedean local field $F$ with separable closure $K$, a locally
  constant cocycle $n$ of $\operatorname{Gal}(K/F)$ in $G_{\mathrm{sc}}(K)$
  whose values normalize $U_K$ through automorphisms $\theta_\sigma$ is
  realized by another `Choice` `b`: the Galois action on $X_*(U_K)$ twisted by
  $\theta$ is isomorphic to the Galois action on the cocharacters of the
  inverse image torus of `b`.

## Mathematical content

The page of `NormalizerCocycleRealizationStatement` gives the argument:
$n(\sigma)=g^{-1}\sigma(g)$ by the vanishing of $H^1$ of simply connected
groups over nonarchimedean local fields, and the conjugate of $T_K$ by the
image $p(g)$ of $g$ in $G(K)$ descends to a maximal $F$-torus of $G$. That
conjugate is Galois stable because $p(n(\sigma))$ normalizes $T_K$, and the
input used for this is exactly that $T_K$ is the centralizer of $p(U_K)$,
which $n(\sigma)$ normalizes. This is the content of
`PreimageTorusCentralizerStatement`, isolated here as the hypothesis.

This file states the implication and does not prove it.
