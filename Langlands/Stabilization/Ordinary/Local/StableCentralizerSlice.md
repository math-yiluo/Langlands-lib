# Stable descent on the distinguished semisimple fibre

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.4.3, p. 362, describes the surjection by stable descent
from stable unipotent distributions onto the stable geometric distributions
over the semisimple class. The warning there about ordinary and stable
descent requires separate stable equations. The stable descent of germs
in III.4.4, p. 363, uses this setting. See also Arthur, *A stable trace
formula III*, §3, pp. 34, 38, for descent in the stable comparison.

`StableCentralizerSliceStatement` derives a local quotient version over
a nonarchimedean local field of characteristic zero. The ambient and
centralizer groups have `StableSource` data. The underlying slice
identifies regular points $x$ in its locus with the corresponding
ambient points $x\eta$. All sufficiently near regular indices on the
centralizer side must belong to the locus. The equations concern stable
rows at these points, with their own nonzero scalar factors.

Suppose each ambient test has a centralizer test satisfying the stable
equations on the specified locus. Then the equations have a linear
realization $c$ on invariant test quotients. Write $K_D$ for the sum of
the ordinary local vanishing subspace at $D$ and the global stable
kernel. With $A$ the identity parameter of the centralizer, every
realization has $K_D\subseteq c^{-1}K_A$. Its transpose maps the stable
geometric fibre at $A$ into that at $D$.

Suppose further that each neighbourhood of $A$ provides, up to nonzero
scalar, every sufficiently near ambient stable row via this slice
(`Covers`). Then $K_D=c^{-1}K_A$ and the transpose maps **onto** the
stable fibre at $D$. These are consequences of realization and coverage.
The theorem does not construct the geometric slice or establish coverage.
