# Independence of characters on a dense set

This is the representation theoretic step in extracting arithmetic constituents from traces as in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.8.8. Here the group may be infinite. `characterSum` is the character of an integral formal sum of a finite family of finite dimensional representations over a field.

## Isolating a simple summand

`exists_coordinate_action` treats pairwise inequivalent simple modules $V_j$ over a $k$-algebra $R$, finite dimensional over $k$. Put $J=\prod_j V_j$. Every $R$-linear endomorphism of $J$ has vanishing off-diagonal entries by Schur's lemma, so the projection onto any one coordinate commutes with all these endomorphisms. The product is semisimple over $R$ and finitely generated over its endomorphism ring by finite dimensionality over $k$. The double centralizer theorem therefore realizes this projection by the action of some $r\in R$. This uses the density argument of `Langlands.Galois.QuadraticFrobeniusPatching.CharacterRigidity` in the case of distinct simple summands.

## Traces

`simple_character_sum` starts with a linear relation among characters of pairwise inequivalent irreducible representations over a field of characteristic zero. A module isomorphism over the group algebra induces an intertwining equivalence, so the coordinate argument applies. The relation extends linearly to the group algebra. Evaluating it on a coordinate projection gives the corresponding coefficient times the dimension of that irreducible representation. This dimension is positive and has nonzero image in the field.

`simple_character_sum_dense` takes integral coefficients and continuous actions with Hausdorff topological field of coefficients. A finite sum of these characters is continuous, so its vanishing on a dense set forces vanishing everywhere. The preceding argument and injectivity of the integer cast give zero coefficients.
