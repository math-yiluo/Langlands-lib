# The line of Haar measures over a nonarchimedean local field

This module specializes the line of Haar measures and the line-valued orbital integrals to
reductive groups over a nonarchimedean local field, in the form used by the simultaneous
transfer of the Library. For a group scheme `G` over a nonarchimedean local field `F`, the
group `G(F) = rationalPoints G` of rational points carries the point topology and its Borel
σ-algebra (the scoped instances of `Langlands.Endoscopy.SimultaneousTransfer.PointInstances`),
which make it a Hausdorff, second countable, locally compact topological group, so every result
of `Langlands.HarmonicAnalysis.HaarLine.Basic`, `Quotient` and `Orbital` applies to it.

All declarations are in `Langlands.HarmonicAnalysis.HaarLine`, those on source data in its
sub-namespace `Source`.

## Source

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1 (2016),
I.2.4 (p. 35): for a reductive group `G` over a local field `F`, `Mes(G(F))` is the complex line
carried by a Haar measure on `G(F)`, and transfer is a map
`I(G̃(F), ω) ⊗ Mes(G(F)) → SI(G̃'(F)) ⊗ Mes(G'(F))` that depends on no choice of Haar
measures. The Library's `Langlands.Endoscopy.SimultaneousTransfer.Source θ` collects the
source data of the simultaneous transfer over a nonarchimedean `F` (MW I.4.11): a Haar
measure `dg` on `G(F)`, a character `ω`, and at each regular point `p` a subgroup of the
twisted centralizer, `neutralPoints (D.model p).i`: the image of the rational points of the
identity component of the group scheme that `D.model p` maps into `G`. This subgroup comes with
an orbit measure `neutral p`. Its tests `tests` use the fixed
`measureFrame`, in which `dg` has coordinate one. This module expresses these data in the lines.

## Results

- `finrank_mes_rationalPoints`: `Mes (G(F))` is one-dimensional.
- `locallyCompactSpace_of_isClosed`: a closed subgroup of `G(F)` is locally compact; the
  instance `Source.locallyCompactSpace_neutral` gives this for the neutral subgroup at each
  regular point, which is closed by the field `closed` of its orbit measure.

For `D : Source θ` and a regular point `p`:

- `Source.normalized_apply`: the normalized orbital form `D.normalized h p f` is
  `sqrtDiscriminant θ p · orbital (rationalTwist θ) p (D.le p) (D.neutral p) D.ω f`.
- **`Source.orbital_haar_change`**: for another Haar measure `dg'` on `G(F)` and an orbit
  measure `m'` for `dg'` on the neutral subgroup,
  `orbital … m' D.ω f = (c(dg', D.dg) / c(m'.dh, (D.neutral p).dh)) · orbital … (D.neutral p) D.ω f`,
  where `c(μ', μ) = haarScalarFactor μ' μ`.
- **`Source.normalizedLine D p f`**, the normalized orbital form as a functional on the quotient
  line `Mes (G(F)) ⊗ Mes(G_p(F))^*` (`G_p(F)` the neutral subgroup): `sqrtDiscriminant θ p`
  times the orbital functional `orbitalLine` of the `Orbital` module.
  `Source.normalizedLine_quotVec`: at `quotVec D.dg (D.neutral p).dh` it is
  `D.normalized h p f`. `Source.normalizedLine_eq`: read in any other Haar measure `dg'` and
  orbit measure `m'` it is the same functional; `Source.normalizedLine_quotVec_of`: its value at
  `quotVec dg' m'.dh` is `sqrtDiscriminant θ p · orbital … m' D.ω f`.
- `Source.tests_withMeasure`: through the identification `toMeasureFrame D.dg` of `Mes (G(F))`
  with the `measureFrame` line, `(D.tests h).withMeasure f` is the test coordinate of `D.dg`
  applied to `[f] ⊗ x` in `Q ⊗ Mes (G(F))`. `Source.tests_withMeasure_vec`: the test `f` with a
  Haar measure `μ'` is `c(μ', D.dg) • [f]`.

## Proofs

The change law is `orbital_haar_change` of the `Orbital` module for the twisted space
`rationalTwist θ`. The line-valued form and its independence are `orbitalLine_quotVec` and
`orbitalLine_eq` of the same module, multiplied by the discriminant factor.
`Source.normalized_apply` and `Source.tests_withMeasure` unfold the definitions of `normalized`,
`integrateForms`, `weightedRestriction`, `measureFrame` and `Tests.withMeasure`.
`Source.tests_withMeasure_vec` follows with `coord_vec` of the basic module.
