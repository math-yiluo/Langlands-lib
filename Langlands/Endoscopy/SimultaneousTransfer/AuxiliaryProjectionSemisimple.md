# Projection of a twisted semisimple point

`twistedSemisimple_project` proves the semisimplicity assertion used in
[`AuxiliaryProjectionStatement`](Auxiliary.md). For an auxiliary extension
$\pi:J\to H$ over any field $F$, if $P\in J(F)$ is
[`TwistedSemisimple`](Source.md) for $\varphi$, then $\pi(P)$ is
`TwistedSemisimple` for $\theta$. This implication requires neither
characteristic zero nor strong regularity. It follows from the geometric
Borel pair definition and the group scheme image results below.

Put $\sigma=\operatorname{Int}(P)\circ\varphi$ and
$\tau=\operatorname{Int}(\pi(P))\circ\theta$. Naturality of inner
conjugation (`innerIso_hom_comp`) and `Auxiliary.intertwines` give
$\pi\circ\sigma=\tau\circ\pi$. Pass to $\bar F$. The groups remain connected
reductive, and the map remains flat, surjective and locally of finite
presentation. Its kernel is central by the equality of the kernel functor
with the image of the given central inclusion and compatibility of kernels
with base change.

Take a $\sigma$-stable Borel pair $T\subseteq B$ of $J_{\bar F}$.
`stableBorelPair_image` uses
[`HomImage.exists_image`](../../GroupScheme/HomImage.md) to factor the two
maps to $H_{\bar F}$ through smooth connected closed images $D$ of $T$ and
$C$ of $B$. Both maps onto the images are fppf and schematically dominant,
the latter because their targets are smooth over a field and hence reduced.

* [The Borel image theorem](../../GroupScheme/CentralIsogeny/BorelPreimage.md)
  `CentralIsogenyBorelPreimage.isBorelSubgroup_image` makes $C$ a Borel
  subgroup. Its central kernel hypothesis allows a positive-dimensional kernel.
* The torus $T$ splits over $\bar F$, so
  `IsSplitTorus.of_schematicallyDominant_hom` makes $D$ a split torus.
  [Maximality of the image](../../GroupScheme/Torus/CentralSurjectionMaximalImage.md)
  follows by `IsMaximalTorus.image_of_centralFppfHom`.
* The map from $T$ to $H_{\bar F}$ factors through $C$. As $C$ is closed
  and $T\to D$ is schematically dominant, `closedImageFactors` gives a
  factorization of the inclusion of $D$ through $C$.

Finally, write either image factorization as $j\circ p$ and let $e$ be
the automorphism of its source induced by $\sigma$. Equivariance gives
$(\tau\circ j)\circ p=j\circ(p\circ e)$. Both sides are factorizations
through a schematically dominant map followed by a closed immersion.
`stableClosedImage` applies
[`SchematicImage.isoOfDominantFactorizations_hom_comp`](../../GroupScheme/SchematicImageComparison.md)
to obtain an automorphism $e'$ of the image with $\tau\circ j=j\circ e'$.
For $C$ and $D$ these are the two automorphisms required for the projected
Borel pair.
