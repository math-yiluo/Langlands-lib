# Ramification of the normalized cover chart

Let $A$ be a Dedekind domain with fraction field $E$, let $L/E$ be
finite Galois, and let $C$ be the integral closure of $A$ in $L$.
For a maximal ideal $q$ of $C$, `chartRamificationIdx` denotes its
ramification index over $A$. The contraction is maximal by integrality.
If its residue field is finite, `chartRamificationIdx_eq_card` identifies
the index with the cardinality of inertia in $\operatorname{Gal}(L/E)$.

The proof uses finiteness of the normalization for a finite separable
extension and the fact that its fraction field is $L$. The Galois action
therefore gives a Galois group for the ring extension. The map from $A$
into $L$ is injective by factorization through $E$. This gives torsion
freeness and hence flatness of $C$ over $A$. Finiteness of the lower
residue field ensures separability of the residue extension. These facts
allow the application of `Ideal.card_inertia_eq_ramificationIdxIn` and
identification of the common index with the index at $q$.

For the first chart of the diagonal cover the residue field condition
holds by `finite_deck_residue`. For a finite diagonal lift, the inertia
order divides the order of the cover field Galois group. The latter
embeds in the endoscopic Levi Weyl group, whose order divides the ambient
Weyl order. This proves `ramification_dvd` and gives `ramification_unit`
under the Weyl unit hypothesis. Under that hypothesis, nonvanishing of
the endoscopic discriminant below $q$ forces index one by
`inertia_of_endoscopic`.
