# Relative homology and trace on the product

Let $k$ have positive characteristic different from the prime $\ell$. Work in the bounded constructible category with $\overline{\mathbf Q}_\ell$ coefficients. Let $g:G\to S$ and $f:X\to S$ be morphisms of separated schemes of finite type over $k$ and let $Z$ be a fibre product, also separated of finite type, with projections $p:Z\to G$ and $q:Z\to X$. Assume $g$ smooth of pure relative dimension $d$.

Write $T_Y=\mathbf 1_Y(d)[2d]$, $\Lambda_g=g_!T_G$ and $C_f=f_!\mathbf 1_X$. These last two objects are `relativeHomology` and `relativeCompact`. For an isomorphism $r:p^*T_G\simeq T_Z$, `relativeHomologyMap` is
$$
b_r:f^*\Lambda_g\longrightarrow q_!p^*T_G\xrightarrow{q_!r}\Lambda_q,
$$
where the first arrow is compact base change. `IsRelativeTraceComparison` requires $\operatorname{Tr}_q\circ b_r=f^*\operatorname{Tr}_g$ after identifying the pulled-back unit with the unit.

`RelativeKunnethStatement` asserts that $q$ is smooth of the same relative dimension and that there is exactly one such $r$. Both $b_r$ and `relativeKunnethMap`
$$
\Lambda_g\otimes C_f\simeq C_f\otimes\Lambda_g\longrightarrow
 f_!(\mathbf 1_X\otimes f^*\Lambda_g)\longrightarrow f_!\Lambda_q
$$
are isomorphisms. The middle arrow is the exceptional projection morphism. The last arrow uses the unitor and $b_r$. Composing with $f_!\operatorname{Tr}_q$ gives $\operatorname{Tr}_g\otimes\mathrm{id}_{C_f}$ followed by the left unitor.

This derives the product comparison used in Ngô, *Le lemme fondamental pour les algèbres de Lie*, p. 117, §§7.4.1–7.4.2. The calculation is for the projection, so it requires neither a group law nor properness.
