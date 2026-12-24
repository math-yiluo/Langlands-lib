# Weyl actions and Galois transport for Tits words

`TitsWordComparisonStatement` concerns any section `n` satisfying
`IsCanonicalTitsSection`. For a split pinning over a field, the action of
`n(w)` on the character lattice is the weight action of `w`.

The second assertion assumes `SimpleTitsComparisonStatement`. Let `K` be a
separable closure of `F` and let `d` be a rational splitting for the affine,
locally finite type group over `F`. Every point `t` with `IsTitsElement w t`
for the induced split pinning lies in the image of `n` on points. This
conclusion allows the index `v` of `t` to differ from `w`, since the
rank-one comparison allows a trivial letter in characteristic two. Moreover,
for each `F`-automorphism `σ` of `K`, the Galois action on the base point of
`n(w)` gives the base point of `n(v)` for a Weyl element `v` whose root datum
automorphism is `σ w σ⁻¹`, using the action of `d`.

## Origin

This is a derived word-level form of the construction of representatives in
Langlands and Shelstad, *On the definition of transfer factors* (1987), §2.1,
and their use with a rational splitting in §2.3. The canonical section
hypothesis supplies reduced expressions, their representatives and the sign
formula of Lemma 2.1.A. The image assertion accommodates the characteristic
two alternative in `SimpleTitsComparisonStatement`, beyond the characteristic
zero setting of the paper. In that case the signs in the product law are
trivial, so deleting trivial letters still gives a point in the image.
