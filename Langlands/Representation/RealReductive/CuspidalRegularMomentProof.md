# Detecting a regular compact Cartan moment

`Langlands.RealReductive.cuspidalRegularMoment` applies
`cuspidalRegularMomentReduction` to the cusp identity limit. Its two
conclusions use different parts of `CuspidalIdentityLimitStatement`.

If there were no compact Cartan, the vanishing theorem would force the
cusp form to vanish at the identity. Thus $f(1)\ne 0$ gives a compact
Cartan without a connectedness assumption.

Now suppose the group is connected. On any chosen compact Cartan, the
identity limit gives a nonzero product of coroot derivatives of the
twisted lift at zero. The reduction uses Fourier uniqueness and finite
differences on the torus cover to find a nonzero coefficient at a regular
shifted parameter $\lambda$. The underlying torus character has differential
$\lambda-\rho$. The Weyl sum yields a function $\Theta$ satisfying the
character formula. Integrating the sum against the given probability Haar
measure on the torus gives a nonzero `cartanMoment` for the specified group
Haar measure. This construction requires no representation realizing
$\Theta$.

The identity limit and Fourier argument follow Wallach, *Real Reductive
Groups I* (1988), §7.6.1 (pp. 254–255, 259), §7.7.2 (p. 260) and §8.7.3
(p. 325). `CuspidalRegularMomentReductionProof` details the shifted
Fourier argument and the normalization of the moment.
