# The central extension inside the norm-one Levi

Write $M$ for the norm-one Levi and $C$ for `wallLeviSign`. The subgroup
`wallLeviExtension` is $U=M^\circ\langle C\rangle$. This choice comes from
the hypotheses of `fullCompactCharacterSum_eq_sum`. The subgroup must account
for elements that fix the compact Levi Cartan pointwise while inducing only
actions already realized by the identity component.

Centrality from `CayleyLeviCenter` gives normality of the cyclic subgroup.
Thus the join is normal and every element of it has the adjoint action of
its factor in $M^\circ$. The quotient $M/U$ is finite as an image of the
finite component group from `compactCartanIdentityComponent`.

For the pointwise stabilizer assume connected ambient group, a real root
with compact inverse Cayley Cartan, the indicated choice of split part and
adjacent positive systems on either side of the noncompact root with the
specified coroot generator. In `exists_wallLeviExponential_mul_sign`, an
element fixing the compact Levi Cartan lies in the maximal compact and fixes
a point on the wall regular for all compact roots by
`exists_compactRegular_of_adjacent`. Hence it is an exponential in the
ambient compact Cartan by `exists_cartan_exp_eq_of_compactRegular`.

This exponential fixes the original coroot because it lies in the Levi.
It also fixes the compact direction and therefore their bracket. On the
complex wall root vector this forces the root exponential to be one. The
normal coefficient in the compact logarithm is consequently an integral
multiple of $\pi$. Applying `exp_wallLogarithm` expresses the element as a
Levi Cartan exponential times an integral power of $C$, which proves
`mem_wallLeviExtension_of_fixes`.
