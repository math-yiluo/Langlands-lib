# The identity-chart vanishing stalk of the specialization cone

Let \(k\) be a finite field and let \(\ell\) be a prime different from its
characteristic. Write \(j:\eta\to T\) for the generic immersion of the origin
trait. For a bounded constructible complex \(B\) on \(T\), let \(D(B)\) be the
restriction to \(\eta\) of the functorial arithmetic specialization cone.

The functor `traitVanishingStalkFunctor` takes the coefficient complex of the
vanishing cycles at the rational closed point on the identity chart. Its maps
come from `chartConeMaps`. The natural isomorphism `traitGenericConeStalkIso`
identifies \(R\Gamma(\bar\eta,D(B))\) with this stalk, and
`traitGenericConeStalkIso_hom_comm` proves equivariance for each element of the
arithmetic Galois group.

The first isomorphism is `traitGenericFibreComparisonNatIso`, which identifies
the geometric generic fibre with the nearby stalk of \(Dj_!D(B)\). The second
arrow of the chart specialization triangle identifies that nearby stalk with
the vanishing stalk because the special restriction of an extension by zero
along \(j\) vanishes. The natural quotient \(B\to Dj_!D(B)\) induces an
isomorphism on the vanishing stalk by `TraitSpecializationCounitQuotient`.
Composing with its inverse gives the comparison. Naturality of the second
arrow follows from the functorial maps of triangles. The Galois compatibilities
of these maps pass to the rational stalk by `pointStalkAction_naturality`.

This construction relates the geometric generic fibre used in the arithmetic
specialization triangle of Fu (2014), Lemma 4.1, to the trait vanishing cycles
in Laumon (1987), §§2.3.2 and 2.3.2.1.
