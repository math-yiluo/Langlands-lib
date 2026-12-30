# A common conjugator and cocycle for a rational reference pair

In the proof of Proposition 4.4.1 of Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations* (2018), a rational reference pair gives a global class on the preimage of a centralizer torus. `CoverDiagram.ReferenceLift` records a geometric conjugator in the simply connected cover and a rigid cocycle in this covering torus. The input includes a coherent family, hence a global rigid cocycle $z_{\rm sc}$ giving the discrepancy of the twist.

`referenceLift_nonempty` assumes that $\delta$ and $\delta'$ are rational and geometrically conjugate via the twist $\psi$, and that the geometric centralizer of $\delta$ lies in the chosen maximal torus $S$. To choose $g_{\rm sc}$, lift the adjoint image of an arbitrary geometric conjugator. Its new image in $G$ differs from the original conjugator by a central element, so the conjugation equality persists.

For $w$ projecting to $\sigma$, the discrepancy identity and rationality of both points show that the image of
$$
g_{\rm sc}^{-1} z_{\rm sc}(w)\,\sigma(g_{\rm sc})
$$
centralizes $\delta$. Its containment in $S$ gives a point of $S_{\rm sc}$ by the pullback defining the preimage. The unique lift lemma from `ConjugateLift` now gives a rigid cocycle with precisely these values. Uniqueness here fixes the conjugator.
