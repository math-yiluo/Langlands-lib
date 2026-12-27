# Compact cuspidal tests in source coordinates

In Arthur, *A stable trace formula III*, §3, Proposition 3.1(a),
pp. 29–30 and 33–34, cuspidality is expressed by vanishing on
properly induced distributions. Its use in §4, proof of Lemma 4.3,
pp. 56–57, takes place at the level of local characters. Compare
Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.4.4, p. 977. We identify the compact test
space on which this vanishing can be used in the presence of central
translations.

For a nonarchimedean local source space $M$, `sourceCuspidalTests`
is the space of compact tests $g$ whose normalized orbital integrals
vanish at all common regular images of proper source Levis. It is
defined directly by the orbital integrals.

* `sourceCuspidalTests_iff` identifies membership with
  `EpsilonBound.Cuspidal` for the image in the almost compact
  quotient. Evaluation commutes with the compact inclusion.
* `sourceCuspidalTests_slices` characterizes cuspidality of an almost
  compact class in the source height chart by membership of every
  compact slice. Evaluation at a point of height $b$ sees only the
  component at $b$, by `OrbitalChart.eval_component`.
* In characteristic zero, assuming `DescentLaws`,
  `sourceCuspidalTests_eq_coannihilator` identifies this same space
  with the common kernel of the forms `EpsilonBound.induced` pulled
  back to compact tests. Indeed, the orbital condition gives zero
  constant terms by separation on the lower spaces, so every
  generator of the induced span vanishes. Conversely the evaluation
  at each common regular image is itself the pullback of a lower
  evaluation through the normalized constant term.
* With identity ambient twist, `sourceFamily_kernel` therefore
  identifies the joint kernel for `sourceFamily` in the ordinary
  lattice chart with this space, independently of the lower orbit
  parameters.

## Translation without a common normalization

`source_orbital_zero` uses the argument of `LeviSeparationReduction`
with two different tests. A central translate has the same adjoint
automorphism, hence the same discriminant and the same neutral
centralizer subgroup. The weighted integrands agree when the test at
$p$ is $g(z\,\cdot)$ and the test at $zp$ is $g$. Even if the
centralizer Haar measures differ, `orbital_eq_zero_of_eq` transports
vanishing by proportionality of the quotient measures. A zero
discriminant factor gives the conclusion directly.

For the identity ambient twist `translate_common_regular` lifts the
inverse central element at each common regular image. Applying this
vanishing argument proves `sourceCuspidalTests_stable` under the full
centre. No comparison of the chosen Haar normalizations is required
for stability. The equality of orbital values used in central
averaging has the separate measure hypothesis of
`ordinarySource_translation`.
