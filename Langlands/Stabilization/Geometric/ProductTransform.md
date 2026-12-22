# Linear maps at the places of a product

The formulas (3.11), (3.12) and (3.12′) of Arthur, *A stable trace formula III*, pp. 39–40, are sums of products with one exceptional factor. One needs to pass between functions representing the local orbital integrals, their regular orbital values, and values at general arguments. This module gives the algebraic part of these changes of coordinates.

Let $V$ be finite and let $L_i$ be complex linear maps from functions on $X_i$ to functions on $Y_i$. The map `productTransform L` takes a product $\prod_i f_i(x_i)$ to $\prod_i (L_i f_i)(y_i)$. For nonempty local sets $X_i$ the construction uses `ProductEvaluation.extend` with ordinary evaluation on the full product. If some $X_i$ is empty then $f_i$ is zero, so the zero map works. Only the restriction to the algebraic span of products is canonical.

`productTransform_single` separates the distinguished coordinate. `map_singlePlaceSpan` identifies the image of `singlePlaceSpan` with the corresponding span for the local images. For the reverse inclusion, lift each local factor of a generator, including the exceptional one, then take their product. This uses no simultaneous choice of a distinguished place for an entire sum.

`productTransform_epsilonFormula` moves the operator through the sum, including the terms defined to vanish outside a local domain. The two theorems `ProductEvaluation.transform_epsilon` and `ProductEvaluation.transform_unstableEpsilon` apply this calculation on the respective generating sets of products. The unstable case uses the tensor transfer hypothesis and assumes that the ordinary factors kill the local transfer kernels, a property preserved by composition with $L_i$.

These results concern linear maps on functions. They do not supply the local orbital integrals or the analytic bounds on representatives.
