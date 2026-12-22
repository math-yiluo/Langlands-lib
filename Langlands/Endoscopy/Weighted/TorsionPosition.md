# An integral representative for the endoscopic torsion factor

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 151–152, uses a choice of representative at the start of unramified
descent. The argument for moving the torsion point appears in the
15 May 2006 manuscript of *L’endoscopie tordue n’est pas si tordue,
intégrales orbitales*, §5.3(iv), p. 60. The weighted paper refers to
§5.3(v). This module gives the torus calculation leading to an integral
representative of the torsion point.

For the endoscopic group $H$ of a [reference diagram](DiagramUnramifiedTori.md),
`TorsionPosition D eps` consists of a maximal torus $S$ defined over $F$
containing $\epsilon$ geometrically and an element $y$ over the maximal
unramified extension carrying $S$ to the reference torus $U$ on geometric
points. In the application $S$ is selected in the unramified centralizer.
The existence of this choice is a hypothesis here.

Given `DiagramWeylLangStatement` and prime-to-$p$ torsion of $\epsilon$,
`TorsionPosition.integral` constructs a `Transport` with an element
$x\in H(F^{\mathrm{nr}})$ such that

* $x\epsilon x^{-1}$ belongs to the unramified integral subgroup of the
  given model of $H$,
* $x^{-1}\tau(x)$ centralizes every geometric point of $S$ for every
  Galois element $\tau$.

Indeed $y\epsilon y^{-1}$ is prime-to-$p$ torsion in $U$. Its unique
preimage under the closed torus inclusion belongs to the unramified
integral subgroup by [central torsion](UnramifiedCentralTorsion.md)
applied to the torus. The intersected model puts its image in the
required unit group. For the chosen arithmetic Frobenius $\sigma$,
both $y$ and $\sigma(y)$ carry $S$ onto $U$. Solve the
[Weyl equation](DiagramWeylLang.md) for an integral $g$ such that
$g\sigma(g)^{-1}$ and $y\sigma(y)^{-1}$ act identically on $U$.
Then $x=g^{-1}y$ and $\sigma(x)$ induce the same conjugation on $S$.
The Galois elements with this property form a subgroup, since $S$ is
defined over $F$. Every Galois element acts on $x$ like an integral
power of Frobenius on a finite unramified field of definition of $x$.
This proves the second assertion, and the correction by $g$ preserves
integrality.

`Transport.rational` deduces the original twisted Galois law for the new
representative from the law for $\epsilon$, using centrality of the
discrepancy. Transporting a commuting unipotent factor requires a further
argument when that factor lies outside $S$.
