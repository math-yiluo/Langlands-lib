# Rational chambers at a leading centralizer

`Langlands.Endoscopy.Weighted.Facet.LeadingChambersStatement` is a geometric input to the use of Waldspurger's descent formula for weights in the leading term calculation. The source is Waldspurger, *Endoscopie et changement de caractéristique, intégrales orbitales pondérées*, §6.8, formula (12), pp. 1804–1805, and §6.9, pp. 1807–1809. The statement isolates the simultaneous choice of coordinates over two fields that is needed to compare the sums and the functions of the heights.

Under the prime and rank bounds, take two inherited realizations with the same transport and invariant metric, matched leading inputs, and aligned centralizers with paired changes of torus as in `LeadingBlockStatement`. Here the admissibility conditions concern the two base positions at depth zero. No position representatives or integrability hypotheses enter. The conclusion gives a single `LeadingFan` with a `LeadingFan.Charts` realization in each field.

## Split apartments

Write $H$ for the leading centralizer, $M'=M\cap H$, and $b=\mathfrak a_M$. The ambient Euclidean space is the fixed apartment `t.flat e ∅`. The centralizer's fixed apartment embeds isometrically over $b$. The two root sets `r` and `RH` are obtained by restricting absolute roots in the respective apartments and discarding zeros. The latter set is transported by the embedding. In particular the statement allows the split ranks to differ.

The image $a$ of $\mathfrak a_{M'}$ is enlarged by the orthogonal complement of the embedded apartment to give `aH`. Indeed those extra directions are killed by every embedded root. They belong to the central space and hence to the Levi flats for `RH`. A separate subset `R₀` of `r` labels the chambers in `CentralizerChambers`. The root system used for the descent calculation is `RH`.

## Faces and heights

For each ambient face $Q$ the common data give a point $q_Q$ in $b$, the inclusion of central spaces for the corresponding Levi root sets, and a transverse offset. The absolute roots of the ambient Levi and parabolic are the zero and nonnegative roots at $q_Q$. Intersecting these sets with the roots of $H$ gives the indices for the second parabolic in `LeadingFan.Pair`. Its `facePair` uses the specified chart inclusions, so the heights of both parabolics are restrictions of the heights at the chosen chamber and its partner.

For height vectors $h,h'$ on the two Levi flats, `κ` projects $h-\iota(h')$ orthogonally to $b$, where $\iota$ is the common embedding. The condition `hκ` lifts the difference of the evaluated heights to a height of $M$ with those coordinates. This gives the common argument of the splitting function in `offsetCharacter_eq_faceCharacter`.

Each realization identifies the ambient projected heights isometrically with the chart heights. It supplies positivity for the negatives of the ambient, restricted and centralizer heights and the `HeightsUnder` relation. For the descent sections it supplies parabolics with common absolute root indices, chamber equivalences, and the height identities of `integral_weight_vertex_eq_sum_descentFaceWeight`. The fields `J` and `X` are indexed for every $Q,L$ with nonzero descent coefficient, while the height identities concern ambient faces. The statement asserts existence of these data. It does not assert the splitting identity or equality of the orbital integrals over the two fields.
