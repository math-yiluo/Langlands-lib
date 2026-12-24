# Weighted Shalika germs over a stable class

The two germ assertions of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.2.4 and II.2.7, concern the
distribution on the ambient group left over after subtracting the proper
Levi terms. We use linear representatives on the invariant test duals in
the fixed measure coordinates of `SourceStability`.

`GermCentre` specifies a nonempty semisimple fibre of a stable Jordan
parameter. It includes finite orbit representatives for the fibre and
unipotent classes in its centralizers, and finite dimensionality of the
local test quotient. `U.Contains L D` says the Levi map sends the entire
source class into the specified ambient class. The subspace
`D.distributions` uses support above the semisimple class, so commuting
unipotent parts are allowed.

`D.near H` restricts the filter of distributions over neighborhoods of
the parameter value to the subspace $H$. For comparison we take $H$ to
be the sum over rational equisingular classes. In the stable case we
intersect it with the annihilator of the stable kernel. The assertion
`D.Expansion U H I P g` requires the range of $g$ to be supported on
the ambient parameter fibre and, for each test $f$, the eventual formula

$$
 I(x)(f) = g(x)(f) + I(u_D(x))(f) + P(x)(f).
$$

Here $u_D$ is the ordinary Shalika projection and $P$ collects all
strictly intermediate terms. In `EndoscopicGermIdentity` the top
representatives agree and have the required geometric support on one
neighborhood. `StableGermValues` requires the top representative to take
stable geometric values over the ambient class on one neighborhood.

For the induction in II.2.8–9 each intermediate term carries both Levi
maps. `GermPairTerm` specifies two lower germs and the corresponding
upper rows. `StableGermTerm` specifies a lower germ for a given system
and compatible stable data on the intermediate group. Each includes
the inclusion of equisingular domains needed to restrict the lower
germ. `GermPairDomain` and `StableGermDomain` select the lower data to
which the respective induction assertions apply. The selections and
the compatibility of the expansions with the weighted integrals are
inputs to this formulation.
