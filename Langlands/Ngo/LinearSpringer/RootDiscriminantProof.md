# The root discriminant at a diagonal matrix

`Langlands.Ngo.LinearSpringer.diagonalRootDiscriminant` proves
[`RootDiscriminantStatement`](RootDiscriminantStatement.md). For the root datum
of $\mathrm{GL}_r$ over a field $k$ and diagonal entries $z_i$ in a field $S$,
put $f=\prod_i(X-z_i)$. The two equalities are
$$
 D(\operatorname{diag}(z))=\prod_i\prod_{j\ne i}(z_i-z_j)
 =(-1)^{r(r-1)/2}\operatorname{disc}(f).
$$
Ngô defines $D$ using all roots in *Le lemme fondamental pour les algèbres de
Lie*, Publ. Math. IHÉS **111** (2010), §1.10, p. 20, and uses its valuation in
§3.6.3, p. 46 (`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`). The sign
in this comparison comes from the normalization of `Polynomial.discr`.

## Evaluating every root

Unfolding `diagonalEvaluation` on the generator `toralLinear S χ` gives
$\sum_i m_i(\chi)z_i$, with integral character coordinates $m_i$ provided by
`characterCoordEquiv`. The root indexed by $(i,j)$ has coordinates $e_i-e_j$
by `characterCoordEquiv_rootDatum_root`, so `sum_rootCoord_smul` evaluates it
as $z_i-z_j$.

`diagonalEvaluation_rootDiscriminant` applies this computation to each factor
of `rootDiscriminant_val`. The roots run over ordered pairs of distinct indices.
`Finset.prod_subtype` realizes these as a filtered product, and
`Finset.prod_finset_product'` groups them by the first index, with the second
index in the complement of $\{i\}$. This step holds over a commutative ring $S$.

## Comparing with the polynomial discriminant

`prod_offDiag_sub_eq_discr` handles $r=0$ by `Polynomial.discr_C` since both
products are empty and $f=1$. For $r>0$, `Lagrange.nodal` gives monicity and
degree $r$. The polynomial splits, and `roots_multiset_prod_X_sub_C` lists its
roots with multiplicities. With the degree bound $r-1$ for $f'$, the resultant
identities `resultant_eq_prod_eval` and `resultant_deriv` give
$$
 \prod_i f'(z_i)=\operatorname{Res}(f,f')
 =(-1)^{r(r-1)/2}\operatorname{disc}(f).
$$
All leading coefficient factors are $1$. By
`Lagrange.eval_nodal_derivative_eval_node_eq` and `Lagrange.eval_nodal`,
$f'(z_i)$ is the product of $z_i-z_j$ over the indices left after erasing $i$.
This works even when several indices give the same value. Composing the
result with the root evaluation gives the second equality in the statement.
