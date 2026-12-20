# Integral Frobenius equations at finite unramified levels

Let $F$ be a nonarchimedean local field of characteristic zero. Write
$\Gamma$ for its absolute Galois group. For a connected reductive group
$G$ over $F$ with reductive integral model $\mathcal G$, let $K$ be
`unramifiedUnit`, the image of $\mathcal G(\mathcal O_{F^{\rm nr}})$
in $G(F^{\rm sep})$.

`UnramifiedUnitLangStatement` asks for a single $\sigma\in\Gamma$
working for every such group and model over $F$. The inverse image of
$K$ on rational points is $\mathcal G(\mathcal O_F)$. Every $x\in K$
has a positive period under $\sigma$, and every Galois conjugate belongs
to $K$ and is a nonnegative iterate of $\sigma$ on $x$. Finally, for
$a\in K$ the equation
$$
  \sigma(b)^{-1} b = a,\qquad b\in K
$$
is solvable exactly when `PeriodicDefect` holds. This predicate says
that for some $n>0$,
$$
  \sigma^{n-1}(a)\,\cdots\,\sigma(a)\,a=1.
$$
The order of multiplication comes from iterating $x\mapsto\sigma(x)a$
at the identity. For a solution the product is $\sigma^n(b)^{-1} b$.

This is a finite-level formulation for the argument of Waldspurger,
*L’endoscopie tordue n’est pas si tordue*, manuscript §§4.2 and 5.7,
pp. 66–68, used for the surviving classes in *À propos du lemme
fondamental pondéré tordu*, §5.4, p. 153. The locus here uses the
algebraic unramified extension. The period condition permits a proof
using a finite unramified extension of degree divisible by $n$ over
which $a$ is defined. With $\sigma$ lifting arithmetic Frobenius,
$a^{-1}$ then gives the generator value of a cyclic cocycle. Integral
cocycle vanishing gives the desired solution by inversion. The
statement requires only the indicated orbit and equation properties
of $\sigma$. It makes no assertion of unrestricted solvability over
the algebraic unramified extension.
