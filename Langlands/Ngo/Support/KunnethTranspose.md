# Double transpose of the proper Künneth map

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.2, printed
p. 117, uses the Künneth isomorphism on a product in defining the cap
operation. `KunnethTransposeStatement` is an auxiliary comparison for
proper maps. It identifies the product map defined using the projection
formula along the family with a composite using evaluation in the opposite
order. This form allows a change of product coordinates to act on the
pulled-back cohomology of the family.

Use separated finite type schemes over a field of prime characteristic
different from $\ell$, with bounded constructible $\overline{\mathbf Q}_\ell$
complexes. Let $g:G\to S$ and $f:X\to S$ be proper. Let $p:Z\to G$ and
$q:Z\to X$ exhibit the fibre product. Properness of $q$ is explicit.
For $d\in\mathbf N$ set $T_Y=\mathbf1_Y(d)[2d]$, $H=g_!T_G$ and
$A=f_!\mathbf1_X$. Fix any isomorphism $r:p^*T_G\simeq T_Z$.

For $K$ on $G$ and $B$ on $S$, `parameterEvaluation` is
$$
g^*(g_!K\otimes B)\longrightarrow g^*g_!(K\otimes g^*B)
\longrightarrow K\otimes g^*B,
$$
using the exceptional projection formula followed by the proper counit.
`productTranspose` sends $q^*f^*(H\otimes A)$ by the square comparison
to $p^*g^*(H\otimes A)$. It applies the pullback of this evaluation with
$K=T_G$ and $B=A$, separates the two factors, and finishes by
$$
p^*T_G\otimes p^*g^*A \xrightarrow{1\otimes e_q}
 p^*T_G\otimes\mathbf1_Z \simeq p^*T_G \xrightarrow{r} T_Z,
$$
where $e_q$ is `productEvaluation`.

The assertion identifies `relativeKunnethMap` with the image of
`productTranspose` under the adjunction bijections for $q$ and then $f$.
The underlying identities are compatibility of proper base change with the
adjunctions and compatibility of the projection formula with the counit.
The comparison retains $r$ on both sides and uses no trace condition.
