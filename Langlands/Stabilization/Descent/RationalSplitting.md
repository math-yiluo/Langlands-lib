# Rational classes in a semisimple stable class

At the end of VI.5.1, p. 693, in *Stabilisation de la formule des traces
tordue*, vol. 2, Mœglin–Waldspurger extend the invariant coefficient
$A^{\tilde G}(V,\mathcal O,\omega)$ to finite unions of conjugacy classes
by summation. In particular they use this operation on stable classes.
`StableCorrespondence.RationalSplittingStatement` describes the indices
of that sum in rational-origin coordinates.

Let $F$ be a number field, $V$ a finite set of places, $A$ a twisted space
as in [StableCorrespondence](StableCorrespondence.md), and $\mathcal O$
a semisimple stable class over $F_V$. For a point $p$ of the class,
`rationalOrbit p` consists of the semisimple tuples $q$ satisfying
$q_v=g_v^{-1}p_v\theta(g_v)$ for some $g_v\in G(F_v)$ at each place.
`rationalClasses O` is the set of all these orbits, without multiplicity.
They are pairwise disjoint and their union is `members O`.

The statement gives two finiteness assertions for this partition.

* At every place assume there is a representative $p_v$ such that the
  full scheme centralizer $Z_v$ has finite $H^1(F_v,Z_v)$. More precisely,
  `Space.FiniteCentralizerCohomology` uses a smooth affine model and a
  finite list of continuous cocycles meeting every class. Then the set
  of rational orbits is finite.
* If every local class has a representative with a `RegularModel`, the
  set of rational orbits is finite. Such a representative is semisimple
  with commutative full centralizer and toric identity component.

The first assertion is the cohomological reduction of the finiteness
used in VI.5.1. The second discharges its hypothesis for strongly regular
classes. Finiteness of the centralizer cohomology in the general singular
case is a separate question. Neither assertion requires a normalization
of measures or a choice of the invariant coefficient.
