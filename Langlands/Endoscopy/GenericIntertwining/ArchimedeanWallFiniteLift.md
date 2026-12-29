# Descent on compact-finite vectors

`FiniteLift` adapts the compact-picture comparison of `ArchimedeanWallDescent` to an injection defined on compact-finite sections. The structure uses a linear map on the smooth section space, with injectivity and preservation of compact finiteness required only on the compact-finite subspace. This lets one use algebraic extensions of lifts through a closed graph.

For pairs of operator curves, `Matches` requires the two ways of lifting each compact-finite input to agree on a set accumulating at some finite parameter. `Matches.propagate` uses admissibility of the original target to expand its outputs in a fixed finite-dimensional space. Thus a scalar test after the lift is meromorphic with the required continuity at regular points, even without continuity of the lift. Uniqueness of meromorphic continuation gives agreement for every compact-finite input on a common punctured neighborhood of each point.

`Matches.productTests` applies this in both directions. The output of the first intertwiner in the fixed picture is compact-finite, as are the composite and the scalar multiple of the original input. Injectivity on these vectors descends the refined product identity on a punctured neighborhood to the scalar tests of the original product.
