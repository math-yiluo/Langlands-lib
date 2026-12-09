# Stable orbital integrals on the two Harris presentations

`HarrisSmallUnitaryData.largeNormalizedStableClassMeasures` sends each
representative of a small stable class to its image in the original group.
Semisimplicity, stable conjugacy and ordinary conjugacy are preserved and
reflected, so the images enumerate the ordinary classes in the original
stable class. The centralizer and coset measures are pushed forward at density
scale one. For an elliptic class, the compact-form measure on the original
datum is supplied by `nonempty_normalized_compactFormMeasure`.

The equality of stable orbital integrals follows term by term. The signs
agree for corresponding representatives, and integrating on the two coset
spaces gives the ordinary orbital integral of the original test function on
one side and of its pullback on the other.
