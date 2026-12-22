# Summing local continuous forms

The elliptic sum on distributions in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.5.7, pp. 134–135, involves one supported form for each elliptic datum. This module proves the finite product step in the duality argument of I.5.9, pp. 138–140. It uses the local coefficient models of `JetEquations`, in fixed measure coordinates.

Suppose each complex test space $X_i$ has a surjection $p_i$ onto a topological vector space $E_i$ with a closed embedding into a product of complex lines. `JetModel.product` uses the product of these surjections. Reindexing by the disjoint union of the coefficient sets gives another closed embedding, by `flatten` and closedness of products of closed embeddings.

For a finite index set, `assemble` sends a family of continuous forms $d_i$ to
$$
   y\longmapsto\sum_i d_i(y_i).
$$
`assemble_bijective` recovers the family by restricting to the individual coordinate inclusions and uses the finite coordinate expansion of a vector for the converse. Composing with the product localization gives `pack`, an injection into the algebraic dual of $\prod_i X_i$. By `range_pack` its image is precisely the subspace of continuous local forms, viewed on global tests.

Let $q:Y\to F$ be a further such localization and $L:F\to\prod_i E_i$ a continuous linear map. `transferSum` pulls the assembled form back by $L$. If $L$ is injective, `transferSum_surjective` follows from `JetDual.pull_surjective` for the closed coefficient model of $F$. If $T:Y\to\prod_i X_i$ satisfies $(\prod_i p_i)T=Lq$, the lifted form is the pullback along $T$. Since $q$ is onto, the following identity is `transferSum_kernel`.
$$
   \mathrm{pack}(\ker(\mathrm{transferSum}))
   =\ker(T^*)\cap\operatorname{im}(\mathrm{pack}).
$$
Existence of the coefficient models and injectivity of the local geometric map are separate hypotheses in this application.
