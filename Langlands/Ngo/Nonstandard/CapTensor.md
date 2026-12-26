# Module tensor products and specialization of cap operators

The degree-lowering operations used in Ngô §§7.4.7–7.4.9 and Proposition
7.7.4 have to be compared at different points. Here the starting data
are module morphisms
\[
 T\otimes H^m(A)\longrightarrow H^{m-1}(A)
\]
for ordinary cohomology sheaves of a bounded constructible complex.
The tensor product is over the condensed coefficient ring. This is an
internal construction for the total stalk. Identifying these morphisms
with the cohomology operation of a geometric action remains separate.

`capSections` precomposes a module pairing with the balanced quotient
and the tensor comparison of the functor forgetting the sheaf condition.
`capSections.naturality` transports commuting squares through these two
maps. Multiplication by a coefficient function on the tensor product
acts on the second factor. By braiding it also acts on the first.
Applying naturality twice gives `capSections.pairing`, the two scalar
identities required by `IsCapPairing`.

On a Noetherian base `capSections.exists_total` constructs linear
operators simultaneously at all points by `IsCapPairing.exists_unique_total`.
The formula on homogeneous germs uses the same section pairing at every
point. `capSections.specialize` applies a transformation of fibre functors
degree by degree. When this transformation transports geometric germs,
`capSections.specialize_apply` shows it intertwines the operators for
any such fixed family of section pairings. The proof reduces to homogeneous
vectors and chooses representatives of both inputs on a common pointed
object. Transport changes the lift of the point on that object and leaves
the sections and their pairing unchanged.
