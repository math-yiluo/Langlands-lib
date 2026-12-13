# Compact normalization for local tori

The group of points of a torus over a nonarchimedean local field has a largest compact open subgroup. This supplies the group-theoretic hypothesis for the normalization of Haar measures on regular centralizers.

Choose a finite Galois splitting field and give it the module topology. A linear retraction exhibits the field inclusion as a closed embedding. In the regular-function topology, the algebraic point description and `AlgPoint.isClosedEmbedding_mapCoefficients` give the same conclusion for the inclusion of point groups. The continuous base-change comparison and the splitting isomorphism identify the larger point group with a finite product of multiplicative groups of the splitting field. Use `HasLargestCompactOpenSubgroup.finiteAlgebraUnits` on that field, take the product, and pull back along the closed embedding.
