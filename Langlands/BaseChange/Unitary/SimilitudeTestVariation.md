# Varying a finite factor in an adelic tensor test

In the comparison of Clozel, *The fundamental lemma for stable base change*, Duke Math. J. 61 (1990), pp. 291–295, the distinguished local test varies with the other factors held fixed. This module makes this operation precise for `SimilitudeTensorTest` on an affine group scheme locally of finite type over a number field.

For a place in the retained finite set, `outsideValue` omits its factor from the product. It keeps both the infinite factor and the indicator of the prescribed levels outside the finite set. The lemma `factor_at` extracts the omitted factor from the product, including the case where the indicator vanishes. The lemma `factor_update` gives the same formula after replacing the component and changing levels within the retained set.

`vary` is a complex linear map from local Schwartz–Bruhat functions to compactly supported continuous adelic functions. To obtain compact support and continuity it uses `similitudeRefinedTensor` with the identity action. The product formula then implies pointwise linearity. `vary_self` recovers the original global function, and `vary_eq` identifies any other tensor with the same updated factors and unchanged outside levels with the value of this map. Thus the substitution also applies to refinements chosen for compatibility with an automorphism.
