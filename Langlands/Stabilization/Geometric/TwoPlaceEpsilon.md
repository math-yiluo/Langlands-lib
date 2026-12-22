# Two-place cuspidality of the product formulas

Arthur, *A stable trace formula III*, pp. 39–41, uses the intersections $\mathcal H_M^0$ and $\mathcal H_M^{\mathrm{uns},0}$ to conclude two-place cuspidality of the functions in Corollary 3.3. This module supplies the linear algebra of the intersections and transports local vanishing conditions to the products.

Let $C_i$ be the local $M$-cuspidal spaces and $J_i$ the local superscript-zero spaces. The arguments work for arbitrary subspaces of the given local test spaces. The product map is assumed to admit `ProductEvaluation` on nonempty local sets. The two places can be anywhere in $V$.

## Computing the intersections

For each $i$, apply `split_preserving` to the quotient by $J_i$ with prescribed subspace $C_i$. Subtract the resulting lift of the quotient map from the identity. The resulting projection has image $J_i$, fixes $J_i$ pointwise and preserves $C_i$. Extend the product of projections by `ProductEvaluation.extend`. It fixes the span of products of $J_i$ and maps the two-place space into the two-place space computed within the $J_i$. This gives `twoPlaceZero_restrict`, and forgetting the subtype gives `twoPlaceZero_eq`.

For `twoPlaceZero_inf_ker`, suppose transfer takes each product to the tensor of its local transfers. Restrict each transfer to $J_i$, with the inverse image of $C_i$ as the local cuspidal space. Apply `twoPlace_inf_ker` on those smaller spaces. The triple intersection is therefore spanned by products with every factor in $J_i$, two distinct factors in their $C_i$, and at least one factor of zero transfer. The unstable place may coincide with a cuspidal place.

## Epsilon values

`twoPlaceValues F` is the span of products of orbital functions having two distinct factors in the indicated local subspaces $F_i$. Assume the ordinary local factors take $C_i$ to $F_i$ and the exceptional factors have the same property on their domains. Each summand of `epsilonFormula` preserves the two witnessing places, by replacement of the distinguished factor. The zero convention outside the exceptional domain also preserves these conditions.

`epsilon_twoPlace` and `unstableEpsilon_twoPlace` extend this calculation to the two global intersections just computed. The unstable version additionally requires the ordinary factors to kill the local transfer kernels. For the application one uses vanishing on induced arguments for $F_i$. The local cuspidality results and the simplification of the trace formula at cuspidal tests are separate mathematical inputs.
