# Transporting real correction data

Let $p=y^{-1}r\tau(y)$ in the Levi chart. `RealCorrection.conjugate`
uses the choices for $r$ to compute both correction products at $p$.
For the semisimple part $s$ of $r$, it uses $y^{-1}s\tau(y)$ and
postcomposes the embedding of the Levi centralizer by conjugation by
$y^{-1}$. In the ambient group the corresponding conjugator is the
image of $y$ under the Levi inclusion.

The identity for the adjoint action at a twisted conjugate identifies its
fixed subgroup with the inverse image of the former one. This proves that
the new embeddings represent the required centralizers. Naturality of
inner automorphisms preserves the commuting square, and the ordinary
conjugate of the unipotent factor is unipotent with the required product.
`RealCorrection.reembed` keeps the abstract groups, their internal map and
the unipotent point in those coordinates. Thus the root subgroups, pole
tests and both projection steps use the same coordinates.

`RealJData.transportCorrections` applies this construction to given maps
$p\mapsto r(p),y(p)$ with $p=y(p)^{-1}r(p)\tau(y(p))$. It changes only the
correction field, preserving the orbit measures and perturbation map at
$p$. A representative constant on each class can be used here. The
construction makes no assertion of independence from arbitrary tests.

This is a coordinate construction for the rank-one calculations of
Arthur, *The local behaviour of weighted orbital integrals*, §3,
and Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
II.1.2–5, as used in V.1.3. It follows from transport of the representing
subgroups and the definitions in `RealCorrection`.
