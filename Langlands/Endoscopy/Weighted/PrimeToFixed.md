# The connected group fixed by a finite-order automorphism

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.2,
p. 142, the topologically unipotent part of a compact twisted point is
written as the exponential of an element in the Lie algebra of $G_\eta$.
Here $G_\eta$ denotes the **neutral component** of the centralizer of
the prime-to-$p$ part $\eta$. This distinction matters when the full
centralizer is disconnected. See also the discussion of components in
*L’endoscopie tordue n’est pas si tordue, intégrales orbitales*,
manuscript §§5.6–5.7, pp. 64–67.

`PrimeToFixedStatement` isolates a general group scheme statement for
this application. Take a connected reductive group $G$ over a
characteristic-zero nonarchimedean local field $F$, with the bound
`WaldspurgerGroupBound F G`, and an $F$-automorphism $\alpha$ satisfying
$\alpha^m=1$ for some positive $m$ prime to the residue characteristic
$p$. In the application $\alpha$ acts by conjugation by $\eta$.

`IsNeutralRepresentative` uses a representative of the entire subgroup
functor on test schemes and a connected open subgroup of this
representative. The latter contains the identity and is also closed,
since its other cosets form the complement after geometric base change.
`IsConnectedFixed` uses this construction for the equalizer of $\alpha$
and the identity. The statement asserts existence of such $i:D\to G$ and,
for every such choice, the following properties.

* $D$ is connected reductive and $i$ is a closed subgroup inclusion.
  The map $j$ on $F$-points is a closed embedding in the rational point
  topologies.
* $\sigma=d\alpha$ satisfies $\sigma^m=1$ and the image of $di$ is
  $\ker(1-\sigma)$. This is the infinitesimal fixed-point condition.
* For a point $g\in G(F)$ with $g^{p^n}\to 1$, being fixed by $\alpha$
  is equivalent to being the image under $j$ of a point of $D(F)$
  with the same convergence property. This is the component assertion
  needed before using the exponential bijection on $D$.

This formulation for arbitrary $\alpha$ and its scheme and topology
claims are derived goals. The cited passages use the twisted setting.
This module states the result without proving it.
