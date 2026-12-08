# The value of a locally constant étale module sheaf

`IsEtaleLocallyConstantWithValue` specifies one module \(M\) such that
every point admits an étale neighbourhood on which the sheaf is constant
with value \(M\). A trivialization of that value on a surjective étale
object gives the condition, using the equivalence between the slice site
and the small étale site of that object.

The value descends from a dense inverse image of a finite locally
constant sheaf. An étale neighbourhood trivializing the original sheaf
has open image and hence meets the dense image. Intersect that
neighbourhood with an étale neighbourhood giving the specified value
on the dense source. The scheme pullback is nonempty above the chosen
pair of points. On it, the two sheaves with constant values are
isomorphic by the inverse-image comparison. Taking a geometric stalk
there gives an isomorphism of their values. Composing with this module
isomorphism gives the required trivialization on the original
neighbourhood.

The value also behaves functorially. Inverse image base-changes the
trivializing neighbourhood. Sheafified scalar extension retains the
neighbourhood and extends scalars on its value. This follows from
commutation of scalar extension with étale restriction and from the
comparison of the left adjoints to sections followed by scalar
restriction. Taking a scalar cokernel gives the scalar cokernel of
the trivializing module, by `restrictionScalarCokernelIso`.
