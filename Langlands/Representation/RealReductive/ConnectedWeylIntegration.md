# Proof of connected Weyl integration

The proof combines the geometry of regular conjugates with the
single-Cartan change of variables from `AbelianCartanWeylIntegration`.
The connectedness used for commutativity is topological connectedness of
$G$. The inner type hypothesis gives regularity almost everywhere.

## Regular elements in Cartan subgroups

For each $g$ in a Cartan subgroup $H$, choose a Lie regular element $X$
of the Cartan in the norm-one Lie algebra. The continuous curve
$g\exp(tX)$ remains in $H$ and is regular for all sufficiently small
nonzero $t$ by `eventually_isRegular_mul_cartanExp`. Hence every
connected component contains a point where the discriminant numerator
is nonzero. On the closed linear realization of $H$, the numerator is
analytic since it is polynomial in the ambient algebra. Its zero set
has Haar measure zero by analytic nonvanishing on each component.
Transferring across the realization proves
`ae_isRegular_cartanSubgroup_of_innerType`.

## Integrability and the sum

In a connected group every Cartan subgroup is abelian. Write $\nu$ for
the compatible quotient measure on $H\backslash{}^0G$, $\eta$ for Haar
measure on $H$ weighted by $|D|$, and $m$ for the Weyl order. The map
$(Hx,s)\mapsto x^{-1}sx$ sends $\nu\otimes\eta$ to $m$ times the
restriction of the group measure to the regular conjugates of $H$.
An integrable function therefore pulls back to an integrable function
on the product. Fubini gives integrability on the quotient for
$\eta$-almost every $s$, and integrability of the integral of the norm
against $\eta$. Since $|D|$ is nonzero almost everywhere on $H$, the
first assertion holds for Haar-almost every $s$. Moving the density into
the integrand gives the second assertion with the stated weight.

The full group equivalence transfers ambient almost-everywhere regularity
to ${}^0G$. Distinct representatives have disjoint regular conjugates
since any conjugation between regular elements identifies their Cartan
subgroups. The family covers the regular locus, so the integral splits
as the finite sum of the integrals over those measurable sets.
`setIntegral_of_abelianCartan` evaluates each summand with the absolute
discriminant and the reciprocal Weyl order.
