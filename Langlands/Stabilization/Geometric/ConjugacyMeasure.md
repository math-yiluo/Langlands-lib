# Invariant measures on a conjugacy class

Let $G$ be a locally compact second countable Hausdorff group with its Borel
sets. Write $C_x$ for the conjugacy class of $x$. `ConjugacyInvariant` means
invariance of a measure under every map $y\mapsto g^{-1}yg$.

`ConjugacyMeasureStatement` concerns a conjugation invariant $\sigma$-finite
measure $\mu$ on $G$.

* If $\mu$ is carried by $C_x$, then for any nonzero conjugation invariant
  $\sigma$-finite measure $\nu$ carried by the same class, $\mu=c\nu$ for
  some finite $c\geq 0$. This scalar is nonzero exactly when $\mu$ is nonzero.
* The class $C_x$ is Borel. For any `OrbitalLift.QuotientMeasure` $m$ at $x$,
  the orbit map $p\colon G_x\backslash G\to G$ given by
  $p(G_xg)=g^{-1}xg$ is a measurable embedding. The restriction of $\mu$ to
  $C_x$ equals $c\,p_*m$ for some finite $c\geq 0$, nonzero exactly when
  $\mu(C_x)\ne 0$.

Being carried by a class here means membership almost everywhere. The class
may have a boundary in the group.

This is a measure theoretic step for the induction of distributions in
Arthur, *A stable trace formula I*, §§1–2, in the normalization of
`OrbitalLift.value`. The proportionality follows from invariance of the
Radon–Nikodym derivatives against the sum and transitivity of conjugation
on the class. It permits comparison with the quotient measure before
passing to the basis of distributions, which can also have nonorbital
vectors. It imposes no regular semisimplicity condition on $x$.
