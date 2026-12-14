# Prescribing the chart centralizer measure

For a unitary point in a standard local chart, `chartTangentSpace` is the subspace of skew elements commuting with its unit. `chartTangentVolume` uses a finite basis of this space and scale one. At a point whose characteristic polynomial in each chart component is separable, `exists_chartTangentVolume` realizes any right invariant Haar measure on the ordinary centralizer as the associated measure of a tangent volume.

The lemmas `associatedUnitaryHaar_map` and `associatedLinearHaar_map` transport a prescribed associated measure to another ordinary centralizer or a twisted centralizer. They apply to any topological group isomorphism acting by the given chart conjugation. The conjugation must carry the reference unit to the target unit or twisted norm, respectively.

## Origin and proof

The tangent subspace and basis argument adapt the construction for similitudes in `KottwitzOrdinaryCentralizerTangentSpace` to the equations `IsUnitaryTangent`. Unique expansion follows by applying the basis representation to the sum in the subspace. `exists_transportedHaar_of_regular` supplies a reference measure for the scale-one volume. By Haar uniqueness the prescribed measure is a positive scalar multiple of it. Multiplying the scale by this scalar gives precisely the required Cayley box masses and leaves the basis and determinant comparisons unchanged.

For transport, `associatedUnitaryHaar_unique` identifies the given measure with the one furnished by `exists_transportedHaar_of_regular` for its volume. The conjugacy criteria in `UnitaryChartConjugacy` then give the stable class or norm condition. The isomorphism furnished by the transport theorem agrees pointwise with the given one, using injectivity of `chartUnit` on the unitary side. Thus the image measures coincide.
