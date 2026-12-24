# Evaluating the integrals in one ambient connected centralizer

In Waldspurger, *À propos du lemme fondamental pondéré tordu* (2009),
§5.4, pp. 153–154, the application of §4.4, pp. 144–147, to the classes
in (5) takes place at a fixed surviving twist. `expansion_at` applies to
that twist. It allows the Levi used to refine the classes to be a proper
subgroup of the neutral Levi centralizer.

`ClassChart.NormalizedAt` is the quotient measure normalization for the
covering classes of this twist. To construct it, `choose_at` reuses the
alignment on a singleton index. If two refined labels coincide, the
injectivity of the indexing equivalence identifies both the ordinary
class and the refined orbit. Their conjugated measures therefore agree.
`choose_measures` gives the covering measures and `exists_measures`
supplies the measures on the faces.

`TwistLevel` specifies the hyperspecial subgroup, origin, ambient Levi
image and character restrictions. Positivity and the centered height
identity give left invariance of the weight under the Levi. `Evaluation`
requires the original distribution to be represented on locally constant
compactly supported tests by the integral with these heights, the group
discriminant and the indicated original orbit measure.

`expansion_at` first chooses heights and normalized covering measures.
For each ordinary class, the Jordan data with subgroup inclusions give a
transport of the Lie stabilizer to the moved group stabilizer. The original
subgroup measure has the mass-one normalization by `Transport.standard`.
This permits the use of `Evaluation`. The chart supplies support,
restriction of the unit test, the discriminant identity and the Levi
coordinates for `ClassPoint.term`. The resulting `IntegralAt` holds for
every assignment of transfer factors on the faces. The proof assumes the
exponential, cover and orbit statements in the theorem signature, as
well as the chart, level, evaluation and comparison hypotheses.
