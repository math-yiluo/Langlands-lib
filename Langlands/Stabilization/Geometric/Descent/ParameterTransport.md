# Transport of the extension by a Weyl representative

This module proves the matrix comparison used in Arthur, *A stable trace formula II. Global descent formulas*, §3, pp. 36–41. Fix a dual model, a maximal torus and two realized Galois elliptic data with torus parameters $t,u$. Use additive coordinates on the dual torus. The acting group $W$ comes with an action of the Galois group compatible with the torus action at the element $w$ under consideration.

`Represents` requires a matrix $x$ in the ambient dual group acting as $w$ on the whole torus. `innerWeyl` consists of elements with such a representative in the connected endoscopic dual group of the **source** datum. Two matrices with the same action differ by a torus point, since the torus is its own centralizer. Thus membership of $w$ in this subgroup can be checked on any one representative. The same argument identifies the kernel of the action by outer automorphisms among datum automorphisms with membership in the endoscopic dual group.

## Comparison of lifts

Let $g$ be the matrix of a lift inducing $\sigma$ on the torus. `Represents.conjugated` proves that $gxg^{-1}$ acts as $\sigma(w)$ by testing on points of the form $\sigma(b)$. The matrix $x^{-1}gxg^{-1}$ thus represents $w^{-1}\sigma(w)$. Multiplying by the chosen lift gives `Realizes.transport_iff`. The lift with matrix $x^{-1}gx$ belongs to the original extension exactly when $w^{-1}\sigma(w)$ belongs to `innerWeyl`.

## Isomorphism criterion

For a connected reductive ambient group, `Realizes.iso_iff` proves that $x$ defines an isomorphism precisely when $wt-u$ comes from the ambient dual centre and the preceding Weyl condition holds for every $\sigma$. Necessity uses the central factor in the isomorphism and the fact that every lift inducing the specified torus action belongs to either extension. Conversely the Weyl condition supplies all the lifts for the conjugated source, and the central shift gives equality on the simply connected preimage torus. `pairExtensionComparison` then yields the isomorphism. This compares the dual data. Preserving a stable semisimple class in an endoscopic group imposes an additional condition.
