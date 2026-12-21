# Scalar extension of a pinned cell

Let \(G\) be an affine group scheme locally of finite type over \(F\).
Suppose \(F\to E\to L\) and \(F\to K\to L\) are towers of fields
inducing the same map from \(F\) to \(L\), with \(L/E\) algebraic.
Let \(P\) be pinning data for \(G\) split over \(E\).
`ScalarPinning.cellMap` constructs a `PinnedOrbit.CellMap` from the
split pinning of \(G_E\) to the split pinning of
\((G_K)_L\) obtained by `ScalarPinning.extend`.
This is a functoriality result for the comparison of rational pinned
representatives in `ScalarPinnedCell`.

The additive map first extends a tangent point to \((G_E)_L\), then
applies the differential of the tower isomorphism
\(f:(G_E)_L\to(G_K)_L\). The first operation changes coefficients on
dual numbers and uses the inverse of the pullback identification.
Both operations preserve brackets by the bracket identities for
coefficient maps, pullbacks and group homomorphisms.
The tangent extension equals \(x\mapsto 1\otimes x\) under the
scalar extension equivalence. Thus `ScalarPinning.vector` gives
the required equation on simple root vectors. The corresponding
torus isomorphism and \(f\) form a commuting square with the torus
inclusions. A vector of weight \(-\alpha\) first has the extended
weight and then the weight transported along the torus isomorphism.
This gives the negative simple weight condition.

For the positive unipotent condition, `positive_pairing` compares
the transported lower cocharacter with the upper positive cocharacter.
The root datum equivalences for field extension and torus transport
preserve positivity in the two bases. The lattice pairing is unchanged
by both maps. Consequently the two cocharacters have the same
positive roots. The inclusion for unipotent subgroups associated to
relative root signs, together with functoriality for \(f\), gives
`unipotent_le`. This argument avoids any choice of common normalization
of the two cocharacters.

Finally a lower positive unipotent point extends to the unipotent
subgroup of the pulled back cocharacter, since this construction
commutes with base change. Its image by \(f\) is positive unipotent
by the inclusion just proved. Naturality of the adjoint action under
coefficient change, pullback and \(f\) shows that this one point
intertwines the adjoint actions on every tangent vector.
