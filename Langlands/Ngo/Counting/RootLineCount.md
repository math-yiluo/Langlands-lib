# The count for a single pair of roots of valuation one

`Langlands.Ngo.Counting.RootLineCountStatement` gives the counting step of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 8.3.8
(pp. 153–154), over the residue field $k=k_v$. Write $q=\#k$.

`RootLineChart` records geometric inputs from Corollary 8.3.5 and Lemmas
8.3.6–8.3.7, together with the regular rational point used on p. 153.
The Picard group $P$ projects onto a group $B$ modelling the full
cocharacter lattice. The section of this projection models evaluation
at a uniformizer. A geometric point is indexed by $(j,x)$, with
$j\in B$ and $x\in\bar k$, modelling
$\epsilon^j U_\alpha(x\epsilon^{-1})$. The section translates $j$.
The one-dimensional torus kernel scales $x$, with geometric Frobenius
as in `TorusCoordinate`.

Write the group law on $B$ multiplicatively. The element $a$ represents
$-\alpha^\vee$. It is distinct from its inverse and Frobenius acts on it
by the sign of the torus. A regular fixed point $(b,x)$ with $x\ne0$
has two incident nodes $(b,0)$ and $(ab,0)$, whose pair is preserved by
Frobenius. The chart assumes this incidence condition and leaves the
permutation of the two nodes unspecified.

For Frobenius-compatible actions, the twisted groupoid is finite in the
sense of `GroupoidCardinality.IsFinite`. For any invariant character
$\chi$ on $P$ with values in the units of a characteristic-zero field,
require $\chi(\mathrm{lift}(a))\ne1$ in the nonsplit case. Then

$$
\#(\ker c)^\sigma\ \#_\chi[M/P] (k) = q.
$$

The first factor is $q-1$ in the split case and $q+1$ in the nonsplit
case. For a character induced by the dual parameter, nontriviality on
the negative coroot is equivalent to nontriviality on the coroot.
The split calculation allows every invariant character. The result
assumes the chart and concerns points over $k_v$. Constructing the chart
on the actual fibre and comparing restriction of scalars are separate
geometric steps.
