# Comparison and stability of the top germ

`germConsequencesLaws` proves `GermConsequencesLaws`, the final
deductions of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, III.7.4(iii) and III.7.6(iii) (stated on
pp. 402 and 406, deduced at the ends of the proofs on pp. 405–406),
which follow the forward implications of lemmas II.2.8–9,
pp. 271–273. The proof uses the coordinate criteria of
`sourceStabilityLaws` to turn each measured integral assertion into a
pointwise identity or stability statement on a submodule of
distributions.

## Geometric spaces at the class

`GermCentre.distributions_eq` applies `sourceOver_eq` with the orbit
representatives of the centre and the singleton of its parameter value.
Clopen localization (`supported_eq_sum`) writes the resulting supported
subspace as a sum with one summand, `geometricAt` of the regular filter
at that value: the annihilator of the tests that vanish locally there.
Consequently the ordinary projection `GermCentre.ordinary` takes values
in the geometric space of the Levi centre (`GermCentre.ordinary_mem`,
from `shalikaProjection_represents`), and the top term of a supplied
expansion takes values in the geometric space of the ambient centre
(`GermCentre.Expansion.mem`, from `geometricAt_regularNear`).

## Intermediate terms

For each intermediate summand, the first half of the induction
hypotheses (prior triplets) applied to the lower germ representatives
gives, on a neighbourhood of the class, either equality of the lower
endoscopic and ordinary germs together with geometric support, or
stable geometric values. The inclusion of equisingular domains carried
by the summand restricts this neighbourhood to the original domain
(`GermCentre.near_mono`). On these geometric values the second half of
the induction hypotheses (a strictly larger Levi in the same triplet),
read through `sourceStabilityLaws`, applies to the upper rows. In the
stable case the two identifications of stable rows carried by the
summand show that the resulting functional is stable for the ambient
group. The finite intersection of these neighbourhoods
(`eventually_all`) treats all intermediate summands at once.

## Comparison

Fix an ambient test. The integral identity, read through
`sourceStabilityLaws`, applies both to the original distribution (which
lies in the geometric source, since the equisingular support does) and
to its ordinary projection. Cancelling these two contributions and the
equal intermediate terms in the two expansions leaves equality of the
top terms on that test near the class. Since both top terms take values
in the geometric space of the ambient centre, whose local test quotient
is finite-dimensional, `eventually_eq_of_geometricAt` gives one
neighbourhood on which the top terms are equal as distributions. The
geometric support of the common germ is `GermCentre.Expansion.mem`.

## Stability

Fix a test in the stable kernel. For a nearby stable distribution on
the equisingular domain, its ordinary projection is again stable by
`eventually_stable_germ`, which uses the finite-dimensional local test
quotient of the Levi centre. The stability assertion, read through
`sourceStabilityLaws`, makes the integral vanish on the test at the
distribution and at its ordinary projection; the sum over the
intermediate summands vanishes there as well. The expansion then forces
the top term to vanish on the test. `eventually_kills_subspace` uses a
basis of the image of the stable kernel in the ambient local test
quotient to obtain one neighbourhood on which the whole kernel is
annihilated. Together with the geometric support of the top term this
is the required stable value assertion.
