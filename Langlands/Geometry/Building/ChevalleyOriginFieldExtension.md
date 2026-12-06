# Chevalley origins in a tower of splitting fields

Let \(k \subseteq K \subseteq L\) be a field tower with \(K/k\) and \(L/k\) Galois and \(L/K\) algebraic. Assume a surjective integer valuation of \(k\) with Henselian valuation ring and a Galois-compatible pinning over \(K\) of an affine group scheme over \(k\). The origin over \(L\) uses the extended pinning and the prolongation of the original valuation.

`henselianSplitChevalleyOriginTowerRestriction` transports the larger split origin along the field tower isomorphisms and restricts its root-function family to the smaller splitting field. The theorem `henselianSplitChevalleyOrigin_fieldRestrict` identifies this family with the original split origin. The prolonged valuation keeps its normalization in the tower. Uniqueness of the split apartment class puts the two origins in the same apartment.

The simple characters agree by naturality of character base change. Evaluating a normalized root map at one and then extending the point gives the unit point of the scalar-extended map. Composing with the inverse group tower isomorphism gives the unit point of the extended pinning. Both root-function families therefore take the finite value zero on these points. The simple characters span the roots, so equality of those values determines equality of the families.
