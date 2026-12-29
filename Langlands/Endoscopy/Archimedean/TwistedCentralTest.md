# Central differentiation of twisted tests

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, p. 428, use left translations for the enveloping center and the transpose action on distributions. `TwistedCentralTestStatement` constructs the action on the test side in the bitorsor model.

Write $B$ for a twisted space with underlying set $X$ and left action of $G$. For $p\in X$, `chartTest R B p` sends a smooth compactly supported test $f$ on $X$ to $g\mapsto f(gp)$ on $G$. There is a unique complex algebra homomorphism $D$ from the enveloping center to the endomorphisms of `OmegaRepresentation.tests R B` satisfying `IsTwistedCentralTest R B D`, namely
$$
 (D(z)f)(gp)=\bigl(\texttt{centralTest}\ R\ z\ (g'\mapsto f(g'p))\bigr)(g)
$$
for all $z,p,f,g$. The operator on the right differentiates the left regular action on the group. The compatibility is a consequence of commutation with right translations, since replacing $p$ by $hp$ replaces $g$ by $gh$.
