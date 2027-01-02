# Twisted conjugation of source tests

Use the right action $c_g(p)=g^{-1}pg$ on the twisted space and the orbital
weight $\omega(x)$ at $x^{-1}px$, in the conventions of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue* I.2.1, p. 28 and I.2.4,
p. 34. `SourceSpace.conjugation` is the rational homeomorphism $c_g$,
with inverse $c_{g^{-1}}$. `SourceSpace.pullConj` takes the Schwartz–Bruhat
test $f$ to $f\circ c_g$.

For a subgroup $H$ of the stabilizer of $p$, `orbital_pull_conj` proves
$$
 O_H(p,f\circ c_g)=\omega(g)^{-1}O_H(p,f).
$$
Here the base point and the quotient measure are fixed. If $H\leq\ker\omega$,
the new integrand at $Hx$ is the old integrand at $Hxg$ times
$\omega(g)^{-1}$. Right invariance of the compatible quotient measure
then gives the formula. If the character is nontrivial on $H$, both
integrands vanish by definition. This argument uses the same convention
for total integrals as `orbital`.

At each strong source point, the discriminant factor stays fixed as well.
`SourceSpace.classOf_pullConj` therefore proves the scalar transformation
law in the source quotient for the connected centralizer measures.
`LocalMatching.solvable_pullConj` multiplies a matching target class by
the same scalar. This gives conjugation stability of the space of solvable
tests used in studying the simultaneous transfer of I.4.11(i), pp. 95–96.
It requires no assumption of solvability for arbitrary tests.
