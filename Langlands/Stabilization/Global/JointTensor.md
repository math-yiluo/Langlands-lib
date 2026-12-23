# Grouping the archimedean factors of a Hecke tensor

`JointTensorStatement` is an auxiliary result for the global product in
Arthur, *The Endoscopic Classification of Representations*, §3.5, p. 161,
before (3.5.9). The product there uses local inputs at all places in a
finite set $S$ containing all archimedean places. For comparison with a
restricted Hecke test one needs a single input at infinity.

Assume `HeckeFamilyProductStatement` in universes zero and
`PlaceTestsStatement`. First the product of arbitrary complex numbers
indexed by $S$ is the archimedean product times the selected finite
product. `selectedFinite` is the inclusion for the second product.
For a `ProductAt` and any vector of local tests the following hold.

* Their `jointFactor`, the pointwise product after projection to each
  infinite coordinate, belongs to `infiniteTests`, the span of joint
  slices. The resulting restricted test equals the original tensor as a
  function on adelic points. `finiteFactors` extends the selected finite
  inputs by zero at the unused places. The outside function in the two
  tests is identical.
* If the twist maps the outside subgroup into itself (`TwistPreserves`),
  the tensor has the corresponding outside level, including invariance
  under twisted right translation.

This concerns decomposable inputs only. It makes no assertion that all
joint archimedean tests are finite sums of pure tensors.
