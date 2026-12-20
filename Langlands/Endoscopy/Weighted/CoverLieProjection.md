# Projection to the simply connected summand

Waldspurger, *À propos du lemme fondamental pondéré tordu* (2009),
§4.4, pp. 144–145, decomposes the Lie algebra of the connected
centralizer into the Lie algebra of its centre and the Lie algebra of
the simply connected cover of its derived group. The projection to the
second summand enters the replacement of the hyperspecial test function
in integral (3). In particular the central component of a topologically
nilpotent vector is integral in the unramified centre.

`RationalLie.CoverLieProjectionStatement` states this projection and the
resulting Lie lattice test for a connected reductive group $G$ over a
nonarchimedean local field $F$ of characteristic zero. It uses the bound
`WaldspurgerGroupBound F G` of §2.1. The maps $H\to D\to G$ exhibit the
simply connected cover of the derived subgroup. The reductive integral
models $N,M$ of $H,G$ admit a map extending the composite $i$, and the
integral points of $N$ are exactly the inverse image of those of $M$.
This formulation extracts a consequence of the argument in §4.4 with
the compatibility of the models explicit. It does not prove existence.

Write $f=di$. The required $F$-linear projection $p$ satisfies $pf=1$,
its kernel is precisely the Lie centre, and $X-fpX$ stays constant on
each rational adjoint orbit. For every topologically nilpotent $X$ in
the sense of the power test in all algebraic representations, it satisfies

$$ X\in\operatorname{lattice}(M)\quad\Longleftrightarrow\quad
   pX\in\operatorname{lattice}(N). $$

The module proves four consequences of `IsCoverLieProjection`.

* `central` applies $p$ to the difference $X-fpX$ and uses the kernel
  description. Injectivity of $f$ also follows from its left inverse.
* `injOn` cancels the common central component of two vectors in one
  orbit with equal projection.
* `equivariant` uses that rational conjugation preserves the Lie centre.
  Conjugate the central difference by $i(h)$, apply $p$, and use
  functoriality of $f$ for the adjoint action to obtain
  $p(\operatorname{Ad}(i(h))X)=\operatorname{Ad}(h)pX$.
* `orbit_unit` realizes adjoint action as the derivative of an inner
  automorphism. Restricting representations along this automorphism
  transports topological nilpotence, so the test holds at every conjugate.
