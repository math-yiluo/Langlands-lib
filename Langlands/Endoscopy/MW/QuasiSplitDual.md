# The quasi-split form with prescribed pinned complex dual

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.5, p. 9, require that the action on the pinned connected
centralizer give the dual group of the endoscopic group. In I.3.3, p. 60,
they endow the larger connected centralizer with a pinned Galois action
and introduce its quasi-split dual over the ground field.
`Langlands.Endoscopy.MW.QuasiSplitDualStatement` isolates the realization
step once the action has been given through a finite Galois quotient.

Let $F$ have characteristic zero and let $K/F$ be a finite Galois
subextension of an algebraic closure. Let $p$ be a split pinning on an
affine complex group scheme $A$, and let $\rho$ be an action of
$\operatorname{Gal}(K/F)$ on its based root datum. There exists an affine,
locally finite type, connected reductive quasi-split $F$-group $H$ with
the following properties.

* There are Galois pinning data $d$ for $H$ over $K$ for which the
  ordinary Galois action preserves the base and sends each chosen simple
  Lie root vector to the vector of the translated root. Moreover
  `PinnedDualAction p ρ d` holds.
* For **each** choice of Galois pinning data over the algebraic closure,
  `PinnedDualAction` holds with $\rho$ inflated by restriction to $K$.
  The comparison may depend on that choice.

`PinnedDualAction` asks for a pinned isomorphism from $A$ to the complex
group obtained by dualizing the based datum of $d$. It intertwines the
pinned lifts of the prescribed automorphisms with the dual pinned lifts
of the star action of $H$. The geometric comparison uses the star action
so that the ordinary action there need not preserve the chosen base.
The construction of the prescribed action from an extension of the Weil
group is a separate question.
