# Testing the inverse on flat algebras

`factor_iso_of_extension` reduces the isomorphism in the cameral
factorization to an extension problem. Suppose the comparison lands in
the root subgroup and is an isomorphism over the discriminant complement.
Assume that the domain and root subgroup have flat affine models, the base
is a domain, the discriminant is nonzero, and the toral algebra is flat
over the base. On a flat test algebra \(A\), localization at the discriminant
is injective. It is still injective on the fixed functor by flatness of
the toral algebra, and on points of the source by affineness. Thus the
comparison is injective on this test. For surjectivity onto the subgroup,
choose the unique inverse image over the localization. If it extends over
\(A\), the extension has the desired image by injectivity on the fixed
functor. `regular_bijective` obtains the required bijection over the
localization by evaluating the restricted isomorphism at the base algebra.

For `iso_of_flat`, remove the presentation isomorphism of the target.
The universal point of the target has a preimage, since its coordinate
algebra is flat. Pull this preimage back along the evaluation map of any
target point to obtain a right inverse. To check the left inverse it
suffices by naturality to do so on the universal point of the source.
There one has injectivity because the source coordinate algebra is also
flat. This proves invertibility on every algebra, including nonflat ones.
