# Stable tame orbits and the full regular locus

Fix a local field $F$, residue field coordinates in $k$, a tame frame $E$
and its field $K\subset F^{\rm sep}$. Fix a finite unramified quotient
$\pi$ with target $\Gamma$, a map $\pi_0$ from the absolute Galois group
of $k$ to $\Gamma$, an action $\rho$ of $\Gamma$ on the datum $D$ and
a root subset $S$. Use the same Levi Weyl quotient on both fields.

`TameRegularParameter` consists of ambient regular orbits over $K$
fixed by all realized tame operators, with the action on the lattice
given by $\rho\circ\pi_0$. `IdentifiesParameters` requires an equivalence
to `RegularParameter` over the separable closure to induce the inclusion
of values on the underlying orbits.

`StableParameterStatement` assumes that $K/F$ is normal, that every
automorphism over $F$ of $K$ is realized by a tame operator and that
`E.MatchesQuotient` holds. This last condition identifies $\pi(g)$ with
the $\pi_0$ image of the residue action for an operator realizing
the restriction of $g$. Then a tame orbit is stable exactly when its
image in the separable closure is fixed under every absolute Galois
element with lattice action through $\rho\circ\pi$. This applies also
to singular orbits.

For the second assertion, suppose the ambient Weyl order is invertible
in the separable closure and prime to the residue characteristic.
Assume also that every element of the separable closure with inertia
orbit of size prime to the residue characteristic belongs to $K$.
There is then a unique equivalence satisfying `IdentifiesParameters`.
For every tame grading the integral locus corresponds to the depth
zero condition `InPiece` on the tame orbit.

This is a comparison of the two Galois descriptions in the setting
of J.-L. Waldspurger, *Endoscopie et changement de caractéristique,
intégrales orbitales pondérées*, §§6.1–2 and 7.1, pp. 1795–1796
and 1809–1811. Normal restriction and extension compare the fixed
conditions. The coordinate inertia bound of `TameRepresentativeStatement`
explains why the field criterion suffices on the full regular locus.
