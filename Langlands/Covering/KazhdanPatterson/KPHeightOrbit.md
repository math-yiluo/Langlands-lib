# Comparison of height densities by orbit integration

The integral `kpOrbitIntegral` of $f$ at $g$ integrates $f(A_x g)$ with
respect to a parameter measure. The support hypothesis says that for $g$
in a compact set the parameters carrying $g$ into a second compact set
lie in a common compact set. It gives continuity for continuous compactly
supported $f$ by parameter integration on compact neighborhoods.

Suppose $A_x$ preserves the group measure and a height $H$, and its inverse
is provided by a change of parameter preserving the parameter integral.
For continuous compactly supported $f,j$, `kpOrbitIntegral_exchange` exchanges
them inside the integral of $f(g)j(A_x g)$ with any continuous invariant
weight. The support hypothesis justifies Fubini, and the two changes of
variables give the equality.

If the orbit integrals are $c(g) F(Hg)$ and $c(g) J(Hg)$ with continuous
factors, `kpOrbitIntegral_density` gives the pointwise identity
$$D(fc)(t)J(t)=D(jc)(t)F(t),$$
where $D$ is `kpHeightDensity`. Indeed, use the exchange identity with a
continuous weight in $H$ and apply `integral_kpHeightDensity_mul` to each
side. Both densities are continuous with compact support. Testing the
difference against its conjugate forces pointwise equality by positivity
of Lebesgue measure on open sets. The same uniqueness argument gives
`kpHeightDensity_shift` by translating both measures in the pushforward
formula. These identities compare orbit integrals without choosing a
separate quotient measure.
