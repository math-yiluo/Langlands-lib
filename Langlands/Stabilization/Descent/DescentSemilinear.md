# Semilinear transport of the connected centralizer and its torus

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.5.2, p. 814, the modified Galois action on $\bar G=G_\eta$
preserves a pinning and restricts to $\omega_{\bar G}(\sigma)\sigma_{G^*}$
on $\bar T$. `DescentSemilinearStatement` isolates a step in constructing
this action. It concerns individual lifts before normalizing the pinning.

Fix a number field, a parameter `p`, a geometric representative `q` of its
first coordinate and a split pinned model `P` on an affine group scheme $H$
over the algebraic closure. The equivalence `e` of its points with the
connected centralizer must come from a closed subgroup inclusion into the
ambient group over the algebraic closure (`Algebraic`). The point image of
the pinned maximal torus must correspond to the intersection with the
ambient torus (`DescentPinned.Torus`).

Assuming `DescentBasedStatement`, for any based lift $n$ at $\sigma$
there are isomorphisms from the Galois base changes of $H$ and its pinned
torus back to those groups. The square of inclusions commutes, and on points
the base-changed section followed by the group isomorphism corresponds via
`e` to $g\mapsto n\sigma(g)n^{-1}$ (`Transport`). The derivation uses
preservation of the two point subgroups and detection of containment of
smooth closed subgroups over an algebraically closed field on points.
It assumes the indicated model and imposes no cocycle law on these choices.
It does not construct a descended group over the number field.
