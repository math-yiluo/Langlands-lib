# Whittaker product at the rational Gauss argument

`exists_gaussWhittakerProduct` specializes the product formula of Kazhdan
and Patterson, *Metaplectic forms*, §II.2, p. 120, to the test tensors of
§II.3, pp. 129–134. The formula `KPRankTwoEisensteinWhittakerProductAt`
for the given cover, splitting and genuine character is a hypothesis.

For the rational torus sum of the tensor, the Whittaker coefficient of the
flat Eisenstein series at the lift of \(\operatorname{diag}(X,1)\) equals
\(\kappa\) times `gaussFlatJacquetSum`. A single nonzero \(\kappa\) works
for all dominant parameters and all \(X\in K^\times\).

`gaussProductMeasures` uses the given self-dual finite measures and the
standard complex volume transported to each infinite completion. Outside
\(S\), the conductor condition identifies the annihilator of the integer
ring with itself. Self-duality then gives mass one. At infinity the measure
is Haar by transport along the complex coordinate equivalence.

The proof uses the canonical upper lifts and the chosen Weyl lifts, which
lie in the lifted levels away from \(S\) and infinity. At finite places,
the shifted tests are nonzero by their value at the identity or the Weyl
element. At infinity nonvanishing of the original functions persists under
multiplication by the height exponential. The local factors give the flat
deformation on the cover by the restricted product formula. The original
torus sum is an Eisenstein section, so applying the assumed Whittaker
product and projecting the chosen diagonal components gives the assertion.
