# Prime-local Lie determinants and dimensions over a field

For an abelian scheme $B$ over $\operatorname{Spec} k$, `fieldLieActionP`
acts on global sections of the Lie sheaf, viewed as a vector space over $k$
via the canonical isomorphism of global functions with $k$. It takes a ring
action by prime-local endomorphisms to a ring action by linear maps, using
`liePSectionOrderAction` on the full open.

`fieldLie_finrank` identifies the dimension with any prescribed local rank.
A chart containing the closed point covers the spectrum. Transporting its
section basis along the ring isomorphism gives a field basis of the same size.

For Harris prime-local data, `fieldLieActionP_det` specializes the tuple's
`DeterminantCondition` at a ring homomorphism $f$ from the prime-local
integer ring of the CM field to $k$. The determinant of the linear combination
of the order basis actions with coefficients $z_t$ equals the evaluation at
$z$ of the prescribed polynomial with coefficients mapped by $f$.
The proof compares entries in the section basis and its transported basis,
applies `HodgeDeterminant.map_polynomial_of_toMatrix`, and uses naturality
of the global-functions isomorphism to identify the coefficient map.
