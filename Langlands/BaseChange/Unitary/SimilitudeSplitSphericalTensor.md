# Spherical tensors and the split similitude unit identity

A `SplitSphericalTensor` has one tuple of component spherical tests in
general linear rank \(n\), and another in rank one. Multiplying along the
cycle forms the two upper tests. Applying the reference field base-change
homomorphism to each ordered Hecke product gives the two ordinary tests.
The general linear fundamental lemma gives concordance in each rank,
so `SplitSphericalTensor.toConcordant` gives a pair for the split orbital
comparison.

The spherical unit of a component is the characteristic function of its
integral subgroup with the volume-one normalization. The product of these
characteristic functions is the characteristic function of the upper
hyperspecial subgroup in the split chart. The field base-change
homomorphism is unital, so the corresponding ordinary product is the lower
hyperspecial indicator. Applying the stable orbital comparison to this
single tensor gives the split regular unit fundamental lemma.
