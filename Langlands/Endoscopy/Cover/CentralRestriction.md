# Restriction of the finite character to a torus

Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2,
uses the torus maps of Constructions 2.7.1 and 2.7.3 in §4.3 (p. 63) and
computes with the parameter of the comparing character in the proof of
Proposition 4.5.1 (pp. 66–67). `CentralRestrictionStatement` gives the
restriction step for a central parameter on a group presented by a torus.

Write $E$ for the cover constructed from the full family of hypercocycles.
Let $c:M\to Z$ kill the image of the simply connected lattice map $f$.
Push out $E$ by the dual of $t\mapsto(c^*t,1)$, then push out by a
character $x$ into the $n$th roots of unity, $n>0$, represented by $t$.
Assume the indicated kernels are central. Given a parameter cochain $u_0$
over $t$, suppose that a continuous character $\mu$ of $E$

* evaluates the kernel at $(c^*t,1)$ and
* has Weil value $c^*u_0$ above $c^*t$ on any class whose torus component
  comes from the universal torus cover, evaluated at that lift.

There is a unique genuine character $\theta$ on the finite cover pulling
back to $\mu$. The following holds simultaneously for all preimage torus
diagrams satisfying `MaximalTorusLiftAt` and `DirectPushouts` for small
compact target groups.

Let $p:B\to Z$ be the projection for the new torus $S$. Its finite label
is $x$ composed with `torusKernelHom p`, represented by $p^*t$. There is a
unique continuous homomorphism of the finite covers giving a cartesian
square over $S\to G$ and satisfying the prescribed formula on the universal
cover of the preimage torus. The restriction of $\theta$ along this map is
genuine and has parameter `pullParameter p u₀`, the cochain obtained by
pulling back $u_0$ pointwise. `HasFiniteParameter` expresses this assertion
on all points of the universal cover of $S$.
