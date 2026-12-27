# Ordered matching after contraction

`ProperInduction.MatrixChart.OrbitMap` is a sufficient condition for descending a matching sum through a parabolic chart. It combines the ordered orbital coordinates of `OrderedLevi` with the character contraction of `ResidualDescent`.

Fix a component representative on the residual group and pad it on the ambient group. Write $S(f)$ for the vector of source orbital values and $T(h)$ for the factor-weighted vector on a pair of tests. Each vector is indexed by the regular elements of the source orbital model at its own degree. Under `Geometry`, `matchesSum_iff` gives

$$ S(f) = \sum_j T(h_j) $$

as the matching criterion for a supported source test and a finite family of pairs. At a point where the sum of tensors is nonzero, at least one summand is nonzero. Both factors of that summand therefore have connected support at the given point. This proves the support condition needed to apply `Geometry.realizes`, also for the empty family. Linearity of each target orbital functional gives the formula.

An `OrbitMap` supplies a map on pairs linked by the two parabolic factors. It requires a common linear map on orbital vectors giving both the source contraction and the image of every target pair. Applying this map to the displayed equality proves `OrbitMap.matches_sum`. The proof allows cancellation between different pairs and needs no matching preimage of a single summand.

`linkedTests_of_orbits` assumes such data at every representative, the ordered residual, image and lifting statements, and the second endoscopic character relation at both keys. The ordered residual statement gives smooth transfer at the upper key and the product relation at the lower one. Transfer produces the upper sum. Its image matches the contracted source by `matches_sum`, and `Generic.ProductECR.tensorRelation` supplies the lower distribution identity on that sum. This establishes `LinkedTests` conditionally. Existence of the orbital map, including compatibility of transfer factors with descent, is a separate geometric requirement.
