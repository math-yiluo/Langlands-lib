# Linear lifts of Tate generators and diagonal blocks

In the specialization in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 7.7.4 and Lemma 7.7.5, the abelian Tate space at the special point is lifted to the full Tate space before specialization. The following construction chooses such a lift compatibly with a prescribed exterior action.

Let $q:L\to V$ be linear over a field $F$, let $M$ carry a compatible action of $\bigwedge_F V$, and let $D:L\to\operatorname{End}_F(M)$ be linear. The submodule `capLiftSpace q D` consists of the vectors $t$ satisfying
$$
D(t)z=\iota(q(t))z\qquad(z\in M).
$$
If each generator has a lift with this property, the restriction of $q$ to the submodule is surjective. `exists_linear_cap_lift` splits that restriction by projectivity of $V$. The composite $\beta$ with the submodule inclusion is a linear section of $q$ whose entire image acts as required. This does not impose equivariance on the section.

## Comparing the two diagonals

`HasIntermediateCaps.of_diagonal` concerns two points $x,y$, with full Tate operators $D,E$, quotient maps $q,r$, and a linear comparison $\sigma$ of the full fibres. It assumes compatible lifts on both sides, equivariance of the inclusions, and the support block identities. At $y$ it also assumes that the affine kernel acts by zero on the selected diagonal. The geometric inputs include a common intermediate extension, the lisse and residue pullback tests on its regular open, and endomorphisms realizing the ambient diagonal blocks at $t$ and $\sigma(t)$ for $t$ in the special lift space.

At $x$, `capLiftSpace_block` moves the action past the inclusion and cancels the retraction. This works on every row. At $y$, `KillsAffineBlock.cap` identifies the generic diagonal for $\sigma(t)$ independently of its choice of lift. Applying the two calculations at $t=\beta(v)$ gives the same endomorphism on the two fibres with generators $v$ and $r\sigma\beta(v)$. `HasIntermediateCaps.of_residuePull` then supplies the comparison for the intermediate extension. The construction needs affine vanishing only on the specified generic diagonal.
