# From integral scales to a based root bijection

The inverse rational isomorphism used for $j_*$ in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3, p. 151, comes from a chain of torus maps in the other direction. `DiagramScaledRoots` is an internal criterion for obtaining a based bijection from the integral calculation in this direction. It works on the full lattices, which can have central summands.

Let $f:Y_H\to Y_M$ be linear, $q:I_M\to I_H$ surjective and $m_i$ positive integers. The hypothesis on each pair is

$$\alpha_i(fy)=m_i\beta_{q(i)}(y),\qquad f(\beta_{q(i)}^\vee)=m_i\alpha_i^\vee.$$

`injective` uses reducedness of the coroot system of $M$ to separate the images. Together with surjectivity this gives `equiv`. Substitution in the reflection formula gives `coreflection`. Applying this identity to coroots and using reducedness again shows that $q$ intertwines the reflection permutations.

Assume now that the images of the simple roots of $M$ are positive for the chosen base of $H$. Evaluate on the image of the sum of positive coroots of $H$. The sign on each root is that of the height of its image. Positivity on simple roots extends to positive roots by addition, and negation gives the converse. This proves `positive`.

A positive root is simple precisely when its reflection preserves positivity on every other positive root. In the converse direction, if all simple roots remain positive, induction by addition makes the reflected root itself positive, contradicting reflection to its negative. The criterion and compatibility with reflection permutations give `based`, the equivalence of simple-root membership.
