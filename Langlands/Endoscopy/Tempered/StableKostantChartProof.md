# Descent using Galois stability of the orbit

`Langlands.Endoscopy.Tempered.stableKostantChart` proves
[StableKostantChartStatement](StableKostantChartStatement.md). Write $H$
for the given regular Cartan vector over $K$. Use the inverse base change
identifications on the group and Lie algebra for the two maps of the chart.
Compatibility of the adjoint action with base change gives `act`.
`KostantGalois.positive` and `KostantGalois.negative` give the two unipotent
subgroup conditions because the Galois action preserves the pinning.

## Regularity of the translated vector

Choose a characteristic map by `Ngo.chevalleyRestriction`. A toral vector
conjugate to $H$ has the same characteristic by adjoint invariance. The
restriction formula on the torus and faithfulness of the affine spectrum
functor give equality of the two evaluation maps on toral invariants. In
particular the root discriminant takes the same value. At $H$ it is a unit
by regularity, since it is the product of the root differentials. Hence
each root differential at the conjugate vector is nonzero as well. This is
`cartan_of_conjugate`.

For each $\sigma$, `KostantGalois.toralVector_tangent` shows that $\sigma H$
is toral, and the orbit hypothesis supplies $a$ with $a\cdot H=\sigma H$ in
the split model. The preceding argument proves the `stable` field of the chart.

## The rational slice point

Over the separably closed field $K$, [separableKostant](../Weighted/SeparableKostantProof.md)
gives a unique slice point $Y$ of the required characteristic in the orbit.
Conjugacy already implies the characteristic condition, so `unique_slice_orbit`
gives uniqueness in the intersection of the slice with the orbit.
If $g\cdot H=Y$, the translated point $\sigma Y$ is on the slice by
`KostantGalois.slice`, and
$$
  ((\sigma g)a)\cdot H = (\sigma g)\cdot(\sigma H)=\sigma Y.
$$
Thus $\sigma Y=Y$. The Lie base change map $e$ carries $Y$ to a fixed vector.
Use `GeometricLie.fixedEquiv` to descend it to a rational $y$. Adjoint
invariance supplies the characteristic equality in `IsKostantValue`.
The inverse of the image of $g$ carries the extension of $y$ to $eH$.
For any other such $y'$, invert its transporter to put its extension in the
same slice intersection. Geometric uniqueness and injectivity of extension
then give $y'=y$.
