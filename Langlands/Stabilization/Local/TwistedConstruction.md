# A linear lift of the twisted defect with uniform spectral identities

`Twisted.TwistedConstructionStatement` combines the geometric and spectral
steps in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.4.4, pp. 975–978. The rapid decay condition comes
from VIII.1.7, with the spectral inputs for the two theta maps as in
VIII.1.8 and VIII.3.6. The uniformity below is a consequence of passing
through orbital classes.

Work in rational charts of a twisted Levi and its ambient space over a
nonarchimedean local field of characteristic zero. Use the characters,
compatible measures and discriminant normalization of `TwistedRows`.
`ComparisonInputs` fixes the ordinary and endoscopic weighted integrals
as in vol. 1, II.1.6, II.1.12 and II.1.15. The map `epsilon C B` is the
linear construction from common regular evaluations in `TwistedMap`.

## Hypotheses

* The named statement hypotheses give the two links and their exterior
  consequence, the dimension bound, the local map and support comparisons,
  patching and evaluation, and the lattice, transport and spectral results.
* `LinkData` and `CompactControl` supply the recursions, individual transfer
  identities, proper comparisons, matched lifting and support estimates
  described in `TwistedLinks` and `TwistedExterior`.
* The two systems of `Coordinates` have zero-dimensional Hausdorff
  parameter spaces. In the special case the ambient parameter separates
  the indicated exceptional classes. `GermComparison` assumes openness of
  the nonvanishing loci of ordinary orbital tests and the expansions and
  comparisons in `Epsilon.GermData` at each parameter, including the
  proper Levi comparisons and the ambient condition away from the
  exceptional set, as in VIII.4.4(2)–(3).

## Conclusions

The domain agrees with `Admissible`. In the cases of `Special t` this
requires vanishing against all geometric distributions over the geometric
classes of the points in `thetaF X`, including the unipotent parts in
their fibres. Otherwise there is no additional restriction. For every
geometric distribution $\gamma$ on the Levi,

$$
\sum_a (\gamma\circ c_a)(\epsilon_{\widetilde M}(f))
  = I_{\widetilde M}^{\widetilde G,\mathcal E}(\gamma,f)
    - I_{\widetilde M}^{\widetilde G}(\gamma,f).
$$

Here $c_a$ takes the compact orbital class at height $a$. Only finitely
many of the functionals in this sum are nonzero. `Epsilon.Realizes`
includes uniqueness on common regular points and a linear compact
correction to ${}^c\theta-{}^c\theta^{\mathcal E}$, with the order of
subtraction explained in `WeightedDifference`.

One complex-linear lift $u$ represents the map on the whole domain.
Each $u(f)$ is almost compact and bi-invariant under some compact open
subgroup, which may depend on $f$. `UniformSpectrum` uses this same lift
for every supplied split-torus realization of the given embedding and
twist. For each realization it identifies the height group with the
projected logarithm image. Under any change of heights over this
identification, suppose both theta classes on $f$ have `HasSpectrum` for
the specified coroot family and set of linear forms. Then the transported
epsilon class has this property on their complex span. The transported
$u(f)$ has the required regular orbital values, rapidly decreasing height
coefficients and coroot-rational Fourier transforms on that span.
The existence of the realizations and the two theta estimates for the
desired representation families are separate inputs to that application.
