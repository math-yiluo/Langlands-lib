# Finite biproducts and ordinary coinduction

`ModuleRep.Biproduct` records intertwining inclusions $j_a$ and projections $p_a$ with $p_a j_a=1$, $p_a j_b=0$ for distinct indices, and $\sum_a j_a p_a=1$. These data are useful for comparing a coinduced pair module with the coinductions of its summands.

Given intertwining inclusions whose sum identifies the product of the underlying spaces with the module, invert that linear equivalence and take its coordinates. Both actions commute with these maps because they commute with the original inclusions. Evaluating the equivalence on a single coordinate proves the projection identities. Conversely the projections recover each coordinate of a vector from the sum of its images, and the identity decomposition gives surjectivity.

`Biproduct.rightAdjoint` applies the counit universal property separately to each projection and inclusion. After composing with the respective counits the desired equations follow from the original biproduct identities. Uniqueness in the universal property then proves them for the lifted intertwiners. No injectivity of the counit as a linear map is needed.
