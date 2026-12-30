# The Jacobian of the radical displacement from the chart volume identity

The theorem `fixerJacobian_of_chartVolume` proves `FixerJacobianStatement` from
`FixerChartVolumeStatement`: once the radical chart of some polynomial coordinates matches the
fixer of the position with the depth-zero lattice in volume, the change of variables of
J.-L. Waldspurger, *Endoscopie et changement de caractéristique. Intégrales orbitales
pondérées*, §5.3, p. 1790, follows from the coordinate computation in
`UnipotentRationalJacobian`.

## Proof

Take the data of `FixerJacobianStatement`: a Haar measure $du$ on $U(F)$ giving
$\{b : u(b)\in K_v\}$ mass one, an additive Haar measure $dN$ on $\mathfrak u$ giving
$\mathfrak u\cap\mathfrak g_{v,0}$ mass one, a vector $z$ of the Lie algebra of $L$ with
`C.RegularIn R` for $l(z)$, $m\in L(F)$ and a measurable $\varphi$.

1. `FixerChartVolumeStatement` gives homogeneous polynomial coordinates $y$ of positive degrees
   whose radical chart image of $\{b : u(b)\in K_v\}$ has the $dN$-mass of
   $\mathfrak u\cap\mathfrak g_{v,0}$, that is, mass one.
2. `Chart.exists_maximalTorus_of_regularIn` turns the regularity of $l(z)$ into a maximal torus
   representing its scheme centralizer.
3. `RationalDisplacement.lintegral_displacement_eq`, with the connected reductive structure
   `C.redG`, these coordinates and this torus, gives the identity of integrals with the factor
   $\Delta^L(z)^{1/2}/\Delta^G(l(z))^{1/2}$.

The Lie subspace `C.radicalLie ν` is by definition `RationalDisplacement.radical ν`, the image
of the differential of the dynamic unipotent subgroup; the Haar measure instance of $dN$ is
passed explicitly across this unfolding.
