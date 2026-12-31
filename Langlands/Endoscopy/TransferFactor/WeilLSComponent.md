# Galois invariance along a connected family

For the multiplier comparison in Langlands–Shelstad (1987), §§1.2 and 3.4,
`Weil.LS.quotient_fixed` considers a continuous family of characters of
$X_*(U)$ starting at one. Suppose the restrictions to the two product
factors are Galois fixed. Choose $n>0$ so that the sum of the two lattice
images contains $nX_*(U)$, using the surjection on geometric points.
For a cocharacter $m$ and a Galois element $\sigma$, the ratio of the
evaluations at $\sigma m$ and $m$ takes values in the finite group of
$n$-th roots of unity. It is constant on the preconnected parameter space,
so it equals one.

`sc_fixed` records Galois invariance under restriction to the simply
connected preimage torus. `neutral` uses the coordinate topology of
[the fixed dual](../LocalDuality/Components.md) to put the family in the
identity component. This is the component group used for the local
Tate–Nakayama values of §§3.2 and 3.4.
