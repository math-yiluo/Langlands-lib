# Root values under simple reflections

`KPApartmentData.val_mem_of_simple` propagates a condition on values at an apartment point
from the simple roots of a reduced root datum to every root. The root labels are characters
assigned to the root indices, and the assignment respects negation. The condition concerns
nonidentity points of the root groups that belong to a specified subgroup `Q`.

For each simple reflection, the lemma assumes a normalizer representative in `Q` that fixes
the apartment point and acts on the root labels by that reflection. Reflection induction
gives a product in `Q` of such representatives carrying any root label to a simple one.
Conjugation by the product preserves membership in `Q` and carries the given root group to
the corresponding simple root group. Since the product fixes the apartment point, normalizer
covariance identifies the two root values.

The lemma uses the normalizer action on root valuations in Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), §6.1.8, and the reflection induction
principle for a reduced root system with a base.
