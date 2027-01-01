# Stable classes in a single twisted chart

`Langlands.Endoscopy.MW.StableChartClassesStatement` concerns a connected
reductive group over a field of characteristic zero with a rational
automorphism $\theta$. We use left coordinates on the associated twisted
space. For semisimple elements we take the condition (st1) of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.4.4, pp. 81–83, as the definition of stable conjugacy.

In these coordinates $p\sim q$ means that $p=yq\theta(y)^{-1}$ for a
geometric point $y$ with $y\sigma(y)^{-1}\in I_p$ for every Galois element
$\sigma$. Here `stableCentralizer` generates $I_p$ from the neutral
centralizer and the fixed part of the centre. This formula defines an
equivalence relation on all rational points. It contains rational conjugacy,
implies geometric conjugacy and preserves semisimplicity and strong
regularity. The equivalence follows from the transport of $I_q$ to $I_p$
by $y$ and the product formula for the Galois difference.

For semisimple $p$, the relation $p\sim q$ is equivalent to equality of
the sets `GeometricTransfer.stableClassInChart` attached to $p$ and $q$.
Over a nonarchimedean local field or a field isomorphic to $\mathbb R$ or
$\mathbb C$, the set for $p$ contains a finite set meeting each rational
conjugacy class exactly once. This last assertion derives from finiteness
of the first Galois cohomology of the full centralizer by restricting a
finite orbit cover of the geometric class. It includes singular semisimple
elements and makes no assertion about the other criteria in I.4.4.
