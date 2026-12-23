# The inversion action above a real place

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.9, p. 1253, treat the factor of the dual torus on which the nonidentity
element of the quadratic Galois group acts by inversion. This statement
records the character extension and the assertions about the norm quotient
used there.

Let $E/F$ be a quadratic extension of number fields, $w$ a complex place
of $E$ over a real place of $F$, and $\sigma$ the nonidentity automorphism.
Write $C_E$ for the idèle class group. The map `atComplex` is the continuous
homomorphism $j:\mathbb C^\times\to C_E$ obtained from the chosen embedding
at $w$, with every other idèle coordinate equal to one. The map `conjugate`
is complex conjugation on units. The map `normProduct` sends $a\in C_E$ to
$a\sigma(a)$, the norm viewed in $C_E$ by extension of scalars.

`RealInversion.Statement` asserts the following facts.

* The image $P$ of `normProduct` is closed and $C_E/P$ is compact.
* $j(z)\in P$ holds exactly when $z=b\bar b$ for some $b\in\mathbb C^\times$.
  This is injectivity of the induced map from the quotient by local norms.
* Every continuous homomorphism $\chi:\mathbb C^\times\to\mathbb C^\times$
  with $\chi(\bar z)=\chi(z)^{-1}$ extends along $j$ to a continuous
  homomorphism $\psi:C_E\to\mathbb C^\times$ satisfying
  $\psi(\sigma(a))=\psi(a)^{-1}$ for every $a\in C_E$.
