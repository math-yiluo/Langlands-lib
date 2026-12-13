# Local trace densities under repeated translation

An admissible Hilbert tensoring image has a finitely generated Harish-Chandra
module when its seed does. Finite generation first passes to the tensor product
with the finite-dimensional factor and then to the image by the Noetherian
property of the enveloping algebra.

On the full slice, `HasSmoothLocalCharacterGerms` requires a smooth compact
representative of the density near each regular point. Multiplication by the
finite-dimensional trace produces a smooth compact representative of the
tensor character on the same neighborhood. The seed's compact-type
multiplicity bound gives trace-class integrated actions for the image, so the
central projector formula supplies the local density of the image.

Right central differentiation preserves smooth compact tests. The
differentiated representative for one translation can therefore be used
in the local trace calculation for a further translation.

`TensoringCharacterProjector.primary` replaces the central element $z$ by
$1-(1-z^n)^n$ for a positive integer $n$. The image of $z$ on the tensor
Harish-Chandra space is already idempotent, so the operator does not change.
The polynomial preserves the values zero and one on comparison characters.
`exists_primaryLocalRegularTraceDensity` applies the local trace argument to
this modified projector. Order one recovers `exists_localRegularTraceDensity`.

`eqOn_regularSet_of_isLocalRegularTraceDensity` compares two continuous
densities of the same representation. On the intersection of two local
neighborhoods the integrated operators agree on each vector, so the trace
pairings agree. Full slice tests distinguish the densities there.
Consequently `exists_primaryDerivative` works for any prescribed density of
the translated representation, allowing a different finite comparison family
on each Cartan.
