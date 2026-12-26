# Cross products with values in a derived tensor product

For the action used in Ngô §§7.4.6–7.4.9, a derived tensor map should
act on ordinary cohomology sheaves with the sum of the input degrees.
`CapDerived.product` is the internal homological algebra needed for this
step. In a braided closed monoidal Grothendieck abelian category with
biadditive tensor product, a derived category and functorial flat
resolutions, it constructs a natural map
\[
 H^i(A)\otimes H^j(B)\longrightarrow H^n(A\otimes^{\mathbf L} B),
 \qquad i+j=n.
\]

Write `Q` for localization from cochain complexes. For maps
\(f:A\to QP\) and \(g:B\to QK\), first apply the product and then map
into the cohomology of \(Q(P\otimes K)\) via \(f\otimes g\) and the
lax monoidal comparison of `Q`. `Computes` says this agrees with first
applying cohomology to `f` and `g` and then using `CapCycles.product`
with the localization identifications (`representative`). The test permits
arbitrary cochain models at the target.

The comparison of `Q` is invertible if the first complex is K-flat.
The proof factors it through the homotopy category, using the tensor
counit on K-flat objects as in `WeilConjectures`'s
`NativeCondensedRealizationTensorModels`. For a pair on which the
comparison is invertible, postcompose `representative` with its inverse
on cohomology. To verify the test for derived arrows out of that pair,
write both arrows as right fractions and resolve the first intermediate
complex by a K-flat one. After precomposing with the isomorphisms induced
by the denominators, the equality follows from naturality on cochain maps
and naturality of the lax comparison.

Every pair of derived objects admits models of this kind. Transport the
product along the two model isomorphisms. Testing on such a pair also
detects equality, which gives `exists_unique` and makes the result
independent of all choices. `product_map` follows by composing the tests
with maps in both variables.
