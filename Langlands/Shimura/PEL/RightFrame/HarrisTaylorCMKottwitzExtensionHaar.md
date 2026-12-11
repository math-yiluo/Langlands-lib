# Right invariance of Haar measure over the Frobenius extension

`extensionHaarRightInvariant` proves that every left Haar measure on the
similitude points over the Frobenius extension in a Kottwitz test datum is
right invariant. This applies in particular to the Haar measure normalized
by the extension level in the twisted orbital integrals.

The affine point topology identifies the similitude points with the
extension-valued points of the smooth connected reductive rational
similitude group. The adjoint determinant character of this group is
trivial. The ultrametric modular-character bound and the determinant-one
Haar scaling formula bound the modular character by one at every point.
Applying the bound to the inverse gives equality. The topological group
isomorphism carries this equality back to the similitude points.

The proof uses the adjoint determinant and ultrametric Haar bounds as in
`Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof`.
Here the group is defined over \(\mathbb Q\) and its points are evaluated over
the supplied nonarchimedean local field.
