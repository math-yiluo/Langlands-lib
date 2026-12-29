# Sheet rotation, fixed points and column norms

`Langlands.Ngo.Hitchin.sheetRotation` proves `SheetRotationStatement`.
Write $a_y(g)$ for the value of $f^*y$ on the sheet indexed by $g$,
$\sigma=\beta^*$ for pullback on units and $\mathrm{ev}$ for
`UnitRestriction.sheetCharacter` at the lift $l$.

## Sheet index

`deckValue_restrict` computes $\sigma(a_y(g))$ on the lift $l\circ\beta$.
The unit stays $f^*y$ because $f\circ\beta=f$. To identify the new sheet,
the proof compares the two projections to $U$ and $Z$ of the pullback
$U\times_Y Z$. The first is the identity. For the second, `deckSheet`
uses the inverse of the index, so

$$
\tau(g^{-1})\circ l\circ\beta
=\tau(g^{-1})\circ\tau(h^{-1})\circ l
=\tau((hg)^{-1})\circ l.
$$

Thus $\sigma(a_y(g))=a_y(hg)$, with $h$ on the left even for a
noncommutative deck group.

## Dual character calculation

For a fixed point $z$ write $y_i$ for its $i$-th coordinate, $u_i=a_{y_i}(1)$
and $v_i=\sigma(u_i)=a_{y_i}(h)$. Let $A_{ij}$ be the coefficient of
$b_i$ in $\rho(h)b_j$. Applying `sheetValue_inducedAction` to $f^*z$ and
using fixedness under $h$ gives $u_i=\prod_j v_j^{A_{ij}}$.
By `dualBasisHom`, evaluation at a character $m$ is
$\mathrm{ev}(f^*z)(m)=\prod_i u_i^{\langle m,b_i\rangle}$. Substitution gives

$$
\begin{aligned}
\mathrm{ev}(f^*z)(sx)
 &= \prod_j v_j^{\sum_i A_{ij}\langle sx,b_i\rangle} \\
 &= \prod_j v_j^{\langle sx,\rho(h)b_j\rangle} \\
 &= \prod_j v_j^{\langle x,b_j\rangle}
  = \sigma\bigl(\mathrm{ev}(f^*z)(x)\bigr).
\end{aligned}
$$

The private lemma `matrix_character` interchanges the products and uses
`Basis.sum_repr` and linearity to compute the exponent for each $j$.
The last line uses the pairing hypothesis and preservation of products
and integer powers by $\sigma$.

## Column norm

Let $N_\alpha$ be the sum of the induced actions and $C_n$ the column of
$n$ in the basis $b$. For every $w\in K(U)$, `sheet_sum_action` identifies
the values of $\mathrm{ev}(N_\alpha w)$ and `deckNorm` of $w$ on the dual
basis. By `dualBasis_hom_ext` they agree on every character. Apply this
equality to $w=C_n(f^*y)$ and use `deckNorm_column` to get

$$
\mathrm{ev}\bigl(N_\alpha C_n(f^*y)\bigr)(x)
=\prod_{g\in G} a_y(g)^{\langle x,\rho(g)n\rangle}.
$$
