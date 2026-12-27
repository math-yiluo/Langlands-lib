# Logarithms of phases on a free character group

This is a calculation for extending the signs in `KCharacterPresentation` to a pairing with complex dual tori. Its intended application is the real transfer-factor comparison in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.3 and I.4.13.

Let $M$ be an abelian group, written multiplicatively. `ZForm` and `RForm` are homomorphisms on $M$ with values in the additive groups of integers and reals, written in Lean using `Multiplicative`. The inclusion `integral` is injective and commutes with precomposition.

The map `period` is $t\mapsto\exp(2\pi i t)$. It is onto the circle by surjectivity of the angular exponential. Its kernel is $\mathbb Z$, so a real form with trivial exponential is integral. The integer at each point is unique, which proves additivity of the resulting integral form. Consequently two lifts of the same circle character differ by an integral form. If $2t=n\in\mathbb Z$, then the corresponding complex unit is $(-1)^n$ by the formula for the exponential of an integral multiple of $\pi i$.

If $M$ is free over $\mathbb Z$, `exists_log` lifts the phase of any $a:M\to\mathbb C^\times$ to a real form by projectivity applied to `period`. This is an assertion about homomorphisms on a lattice and requires no continuous choice of argument on the circle.
