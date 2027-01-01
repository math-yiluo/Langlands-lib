# Localization and endoscopic change of parameters

`PrenormParameters.ParameterChangesStatement` asks for `Changes C` for each
comparison of the two parameter spaces. The source for the three formulas is
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.1.4, p. 757, and VII.1.7, pp. 763–765. The input maps are the
`StableParameters.Change` data of `ParameterCoefficients`. These include the
torus map, Weyl embedding, Galois restriction, shift cocycle, intertwining
identities and inclusion of the connected Weyl groups. Their geometric choice
is external to this assertion.

## Restriction

At a place $v$, take a change `r` to coordinates over $F_v$ satisfying
`IsRestriction`. In the localization application `r.restrict` is the chosen
map from the local absolute Galois group to the global one. The formula holds
for every such change. The torus value is `r.torus` applied to the original
point. The Weyl value is `r.weyl` applied to the original cocycle restricted
along `r.restrict`. There is no extra shift. For any supplied local chambers
there is a unique normalized pair in these left cosets, giving exactly the
localization of the image under `C.phi`. This formulation allows the choice
of positive system to be made after localization.

This is a parameter assertion. Applying it to the ordinary value of a
rational class uses the representative formulas of `ParameterClasses`.
Identifying an independently supplied local class injection requires its
local representative formula. At archimedean places the ellipticity criterion
compatible with the parameter is the fixed-centre equality VII.1.2 (5),
p. 756. The exception in VII.1.4 precludes inferring the elliptic-torus
condition (4) from this equality there.

## Endoscopic image and the square

In `endoscopic` the source is the endoscopic space and the target is the
original space, both in geometric frames. The torus map of `f` is the
inverse identification of VII.1.7. For a positive input $p$, `EndoscopicImage`
asks for a positive output $q$ with this torus value and

$$
  \omega_q(\sigma)\big(j(\omega_p(\sigma)) c(\sigma)\big)^{-1}
       \in W(\mu_q),
$$

where $j$ is `f.weyl` and $c$ is `f.shift`. This is a left correction,
measured in `localWeyl` at every torus lift of the target point. The statement
requires existence and uniqueness of this positive representative, and
identifies its image under the target comparison with `f.onStab` applied to
the source comparison. This describes the map before and after taking
conjugacy classes, without a rational representative hypothesis.

In `square` the two vertical changes are restrictions with the same Galois
map. The torus maps and Weyl embeddings commute and the upper shift restricts
to the lower one via the target Weyl embedding. The resulting square commutes
on every parameter. This gives the individual place equality used in
`System.Parameters.EndoscopicLocalization`.

## Scope of the local correspondence

VII.1.8(i), pp. 765–766, takes a local diagram of corresponding semisimple
stable classes to equality of parameters under the endoscopic map. In the
proof the two products of Weyl cochains lie in the same left coset of the
target connected Weyl group. The converse existence assertion of VII.1.8(ii),
pp. 766–767, starts with an endoscopic **class** outside the ramified places
and requires (nr3) and (nr4) of VII.1.6 on its **image parameter**. These are
the integral orbit and inertia conditions of `LevelComparison`. The square
alone makes no assertion that a diagram exists, locally or globally.
