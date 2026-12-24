# Realizing invariant integral forms in an apartment

Fix a chart $C$ with character lattice identified with $D.X$, and let
$K$ be the separable closure of $F$. For an integral linear functional
$w$ on $D.X$, `Chart.geometricDirection` is the cocharacter of the split
chart torus over $K$ corresponding to $w$ under the perfect lattice
pairing. `directionPoint` evaluates it at a unit $u$ of $K$.
`characterValue_directionPoint` shows that the character labeled by
$\chi$ has value $u^{w(\chi)}$. The embedding into $G_K$ includes the
conjugation by the chart point, as expressed by `Chart.point_eq`.

Suppose $C$ realizes the transport $t$, and $w$ is invariant under every
$t.\mathrm{weight}(\tau)$. For $\sigma$ in the absolute Galois group,
`WeightImage.exists_realizedBy` gives a tame operator $\tau$ realized by
$\sigma$. The torus condition in `Chart.Realizes` computes the transported
character values of the point evaluated at $\sigma^{-1}u$. Applying
$\sigma$ to these powers and using invariance gives the character values
of the point at $u$. The characters separate split torus points, so
`Realizes.direction_equivariant` identifies their images in $G(K)$.

`Realizes.exists_inApartment` applies `CocharacterDescent.exists_of_equivariant`
to descend the embedded cocharacter. Rewriting its values in the unit
coordinates of the multiplicative group gives `C.InApartment` for the
original $w$. This supplies the descent step for constructing rational
face parabolics in the setting of Waldspurger, *Endoscopie et changement
de caractéristique*, C, §§4.7 and 5.3.
