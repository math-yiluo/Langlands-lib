# Regrouping the block power tensor for a refinement

Setting: \(F\) is a nonarchimedean local field, \(n\) is nonzero in \(F\), and the covers have coefficients in the \(n\)-th roots of unity. A family of central two-cocycles \(K_s\) on \(\mathrm{GL}_s(F)\) is twisted by the determinant twist of a pairing \(H\) at an integer \(c\), with local splitting data \(D_s\) for every rank. \(B\) is a block shape of positive length with a refinement \(S\) whose inner and flattened shapes have positive length; comparison maps are supplied for the inner and flattened block Levis. The representations are a family \(\alpha_k\) of genuine smooth representations of the flattened block covers; `KPFamilyRep` names the genuine smooth representations of the rank-\(s\) member of the family, and `nestedRankRep` reads \(\alpha\) in nested coordinates by transport along the size equalities.

The tensor over the flattened index set is linearly equivalent to the
tensor of the outer blocks' inner tensors. The equivalence first regroups
the indices and then transports each vector space along its rank equality.

The determinant-power presentation reads the action on the flat tensor
as the external tensor of the fine factor actions. The corresponding
inner presentations read the action on the nested tensor in the same way.
The rank transports intertwine these actions coordinate by coordinate,
which gives equivariance on pure tensors and then on the tensor product.
