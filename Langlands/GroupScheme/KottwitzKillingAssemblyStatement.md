# Assembly of trace decompositions for commuting factors

`Langlands.GroupScheme.KottwitzKillingAssemblyStatement` concerns the Killing forms of two finite-dimensional Lie algebras $A,C$ over a field $K$. Let $Z$ be a common parameter space with linear maps $a,b$ to $A,C$, respectively, on which the two pulled-back Killing forms agree on the diagonal. Take a finite family of pairs of linear maps $i_t:X_t\to A$, $j_t:Y_t\to C$. Assume on each side that

* every element of each image belongs to the linear span of brackets of pairs of elements of that image,
* the image commutes with the image of $Z$ and with every other indexed image.

Suppose the two Killing forms on each pair of images, pulled back to $X_t,Y_t$ and evaluated on the diagonal, admit a `KottwitzHilbert.TraceDecomposition` of index $r_t$. Then the diagonal values on
$$
a(z)+\sum_t i_t(x_t),\qquad b(z)+\sum_t j_t(y_t)
$$
admit such a decomposition of index $\sum_t r_t$ on the respective product spaces. No injectivity or spanning hypothesis on these total maps is required. The maps out of $Z$ need only commute with the indexed images, and the bracket-span condition does not require the images to be Lie subalgebras.

This internal lemma isolates the orthogonality and finite addition used to compare the zero weights in `KottwitzKillingZeroWeightStatement`. In that application one can use trace-zero factors as in `KottwitzKillingDivisionStatement`. Identifying the product spaces with the zero weights is a separate geometric step.
