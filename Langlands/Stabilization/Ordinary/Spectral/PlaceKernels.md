# Pure kernels restricted to the height subgroup

Arthur, *A stable trace formula I*, §3, pp. 38–39, and §6, pp. 88–89, motivate interpolation of ordinary level traces in the finite inversion problem for (6.6). This module derives the two kernel algebra hypotheses of `KernelPairs` and `FibreInversion` from corresponding hypotheses at the individual places.

Let $p:X\to\prod_v G_v$ be a group homomorphism with finitely many coordinates. Take families $k_{v,j}$ and $K_j$ of compactly supported continuous functions on the local groups and on $X$ respectively. `KernelAlgebra.Products` means

$$
 K_j(x)=\prod_v k_{v,j_v}(p(x)_v).
$$

`product_span` shows that the corresponding product with each factor in the span of its local generators belongs to the span of the $K_j$. It uses the algebra of all scalar functions on $X$. After pulling the local functions back to $X$, the finite product of the spans is the span of the set of products by `Submodule.prod_span`. Choosing one generator at each place identifies these products with the functions underlying the $K_j$. The linear map forgetting continuity and support then gives the desired span membership among compactly supported functions.

If the local spans contain the translates of their generators, `translated_products` gives the same property on $X$ by translating in every coordinate. Assume also that $p$ is injective and each local family satisfies `KernelAlgebra`. Then `algebra_products` proves the pointwise algebra, conjugation and separation conditions for $K$. Span induction and `product_span` give multiplication and conjugation. Translation of the local nonvanishing condition supplies products nonzero at any prescribed point $x$. To separate $x$ from $y$, use such a product. If it takes equal values there, multiply its factor at a coordinate distinguishing $x,y$ by a local separating function. The two values then differ because their previous common value was nonzero.

`level` specializes both results to the subtype inclusion of `CentralFibre.localDomain` into the product of the point groups at the places of a level. The level kernels with these restricted underlying functions are supplied, so compact support, finite rank, inversion invariance of the measure and central lifting are still required. No surjectivity onto the local factors or independent variation of their heights is assumed.
