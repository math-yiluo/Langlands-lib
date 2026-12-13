# Pointwise transformations of the rank-one spherical integrand

Write $s$ for the swap of adjacent indices $i<j$, and $x(c)$ for the lifted
upper transvection at $(i,j)$. For a compatible lattice character $\omega$,
`rootValueAt` evaluates
$$
R_g(c)=f_\omega(\kappa(s)^{-1}x(c)g).
$$
This is the integrand in the rank-one calculation for spherical functions.
The transformations are derived from the splitting axioms of
`CoverSphericalModel` and the elementary matrix identities used in
`PositiveIntertwiningSpherical` and `KPSimpleIntertwiner`.

* A right integral factor leaves $R$ unchanged and a central factor acts by
  the central character, by the semi-spherical properties of $f_\omega$.
* Left multiplication of $g$ by the lift of an upper unipotent $u$ translates
  $c$ to $u_{ij}+c$. Indeed the upper unipotent matrix formed by stripping
  that transvection from the product has zero $(i,j)$ entry. Conjugation by
  $s$ therefore preserves upper unipotence, so the extra factor disappears.
* An integral diagonal $d$ rescales $c$ by $d_i^{-1}d_j$. The conjugate of
  $d$ by $s$ is again integral diagonal and acts trivially on the left.
* For left multiplication by $t(a)$ the rescaling is
  $\varpi^{n(a_j-a_i)}$ and the remaining factor is $\omega(sa)$, by the
  permutation conjugation rule for the lifted lattice.
