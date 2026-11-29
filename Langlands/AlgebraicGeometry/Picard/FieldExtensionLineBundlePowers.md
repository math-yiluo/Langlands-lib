# Comparing tensor powers after an algebraic field extension

An isomorphism of line bundles after a finite field extension gives an
isomorphism of their tensor powers of degree the extension degree. The
proof chooses simultaneous local frames and expresses the pulled-back
isomorphism as a family of units comparing the two transition cocycles.
Taking norms commutes with restriction and raises the original transition
units to the extension degree. The norm units compare the two power
cocycles, which describe the actual tensor powers of the original bundles.

`AlgebraicFieldExtensionLineBundlePowersStatement` is proved by
`algebraicFieldExtensionLineBundlePowers`. For a quasi-compact and
quasi-separated field scheme, the same comparison
after an algebraic field extension implies an isomorphism of some positive
tensor powers. The original isomorphism descends to a finitely generated
subalgebra. Since the field extension is algebraic, that subalgebra is a
finite-dimensional domain over the base field and hence a field. Apply
the finite-extension norm comparison at this stage.

This is the norm step in passing the theorem of the square from a finite
field extension to a positive tensor power in Raynaud,
*Faisceaux amples sur les schémas en groupes et les espaces homogènes*,
LNM 119 (1970), Chapter IV, Theorem 2.6, printed pp. 64–66.
