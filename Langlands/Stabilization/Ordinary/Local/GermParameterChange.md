# Proximity and support under a change of parameter

Let $p$ send the regular indices of an orbital quotient $A$ to a topological space $T$. Let $d:T\to Z$ be continuous and closed with finite fibres. `GermParameterChangeStatement` gives four equalities. For any $C\subseteq Z$, using $d\circ p$ at $C$ gives the same objects as using $p$ at $d^{-1}C$ for

* the filter `regularNear` of regular indices,
* the subspace `supportedOn` given by the sum of local duals,
* the filter `nearClasses` of distributions.

For any further set $U\subseteq Z$, the equality also holds for `equisingularNear` on replacing both $C$ and the permitted set $U$ by their inverse images. These are full inverse images, possibly empty. The statement does not require $C$ or $U$ to be finite.

## Origin

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.2.1–2, pp. 260–261, use proximity of distributions to semisimple classes. In II.2.6, after (5) on p. 269, they pass from a condition on matching supports to proximity on each endoscopic Levi. The statement here isolates the topological step for the orbital quotients used in that passage. A closed continuous map gives the same neighbourhoods after pullback to the complete fibre, and finiteness lets the dual there split as the sum of the local duals. The geometric maps and these hypotheses on them must be supplied separately.
