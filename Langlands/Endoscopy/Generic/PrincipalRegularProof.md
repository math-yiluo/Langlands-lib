# Proof of the principal regular coefficient comparison

`Langlands.Endoscopy.Generic.principalRegular` proves
`PrincipalRegularStatement`. This is the comparison underlying Varma,
*On descent and the generic packet conjecture*, proof of Theorem 6.15,
equation (6.1), under the test hypotheses in `PrincipalRegular`.

First ECR1 and the two realization identities give $D(f)=T(h)$ for
matching tests. For an adjoint change of test $\tau$ realizing a
permutation $e$ of the connected regular indices, apply this to the
zero test and the chart difference. By linearity,
$T(B_n(\tau y))=T(B_n(y))$ eventually. Uniqueness of the limit and
reindexing by $e$ give equality of the two combinations of the regular
distributions with coefficients $b_{e^{-1}i}$ and $b_i$. The auxiliary
lemma `regularCoeffs_ext` turns pointwise equality into equality of linear
maps and applies linear independence to recover each coefficient.
Choosing $e(k)=j$ gives $b_k=b_j$.

For every twisted Lie algebra test $x$, take $y$ from the transfer
hypothesis. Eventual equality on the matching charts gives the same
limit on the two sides. Factor out $b_j$ on the connected side and use
the transfer formula for the sum of regular distributions. Applying
`regularCoeffs_ext` on the twisted side now yields
$c_r=b_j(zd)a_r$ for all $r$. At any index of norm $d$, multiplicativity
of the norm and the two unit norms give $|b_j|d=d$. Positivity of $d$
permits cancellation.
