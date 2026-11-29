# Rational maps on embedded open subschemes

`partialMapOfOpenImmersion` represents a morphism on a dense open
immersion as a partial map using the isomorphism onto its open image.
The morphism factors through the maximal domain of its rational map
when the source is reduced and the target separated.

`rationalMap_eq_of_common_dominant_test` compares two partial maps
from a reduced scheme to a separated scheme. A test scheme maps to
both domains with the same dominant composite to the ambient source,
so it factors dominantly through their intersection. If the two
composites from the test scheme to the target agree, then reducedness
of the intersection and separatedness of the target give equality
on the intersection. The partial maps define the same rational map.
