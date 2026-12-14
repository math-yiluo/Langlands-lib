# The image of one relative Frobenius on the abelian tower

`VirtualDieudonne.abelianPull` is the pullback on the inverse limit of the
finite Dieudonné modules of the abelian torsion groups. Under the finite
realization's `CompatibleWithFrobenius` hypothesis, `abelianPull_one`
identifies the image for relative Frobenius with the image of the integral
semilinear Frobenius.

For a finite group the projection to the original scheme characterizes
relative Frobenius by the pullback property. The finite comparison thus
computes its pullback on all tensors `1 ⊗ x`. These tensors exhaust the
base change because Witt Frobenius is surjective over a perfect field.
For the abelian tower, the projection formula on torsion identifies this
map after the base change isomorphism. The finite image test at level two
then gives the integral equality. Postcomposition with a tower isomorphism
preserves the pullback image by contravariant functoriality.
