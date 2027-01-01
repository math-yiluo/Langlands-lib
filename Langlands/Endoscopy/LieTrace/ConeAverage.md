# Comparing two transformations on tests

`Cone.compare` is the change of variables needed to pass from ambient dilation to transverse dilation. Let $X$ be a proper ultrametric normed additive group with additive Haar measure $\mu$. For homeomorphisms $A,e$ suppose

$$(A^{-1})_*\mu=a\mu,\qquad (e^{-1})_*\mu=b\mu.$$

Let $D$ be a distribution and $f$ a Schwartz–Bruhat test. At each $x$ in its support, suppose $Ax=k y$ and $ex=l y$ for some $y$ and isometries $k,l$ preserving $D$ in the sense of `ScalesOn D univ` with factor one. These data may depend on $x$. Then

$$bD(f\circ A^{-1})=aD(f\circ e^{-1}).$$

To see this, let $L$ be a compact open additive subgroup and put $d(x)=D(1_{x+L})$. For any $L$-invariant test $h$, `average` proves integrability of $h d$ and the identity

$$\int h(x)d(x)\,d\mu(x)=\mu(L)D(h).$$

For a coset indicator, $d$ is constant on its support and translation invariance gives the volume $\mu(L)$. The identity and integrability extend to all invariant tests by `latticeCosetSpan` and induction over the span.

Both pullbacks of $f$ have a common period subgroup given by a sufficiently small closed ball about zero. This follows from `eventually_add_eq_of_mem_schwartzBruhatSubmodule` applied to both tests. The ultrametric inequality makes this ball a subgroup. Positive radius makes it open, and properness makes it compact. For this choice of $L$, pulling the indicator of $k y+L$ back by $k$ gives the indicator of $y+L$, since membership is determined by distance. Invariance gives $d(Ax)=d(y)=d(ex)$ on the support of $f$.

Finally `average_map` expresses $\mu(L)D(f\circ A^{-1})$ as $a\int f(x)d(Ax)\,d\mu(x)$, and likewise for $e$. Cross multiplication and cancellation of the finite positive ball volume give the comparison. No regularity of the pointwise choice of isometries enters the proof.
