# Producing a unit filter from eigenvectors

For a `Langlands.Analysis.RayleighSystem` write $T_i(n)$ for the operators,
$Q(n)$ for their sum of squares, $J$ for the ambient map, and $L(n)$ for
an auxiliary linear map into a real normed space.

`tendsto_unitFilter_of_eigenvectors` assumes the following along a parameter
filter $P$.

* Eventually $\|Jv_n\|=1$ and $Q(n)v_n=b_nv_n$, with $b_n\to1$.
* The bracket bounds of `RayleighWordBound` hold eventually for both $J$
  and $L(n)$ with the same coefficient $\delta_n\to0$.
* The auxiliary energy inequality `EnergyBound` holds eventually and
  $L(n)v_n\to0$.

Then $n\mapsto(n,v_n)$ tends to `unitFilter P L`. In particular this gives
nontriviality if $P$ is nontrivial. The proof uses `BracketBound.norm_word_le`
for each of the two maps. The auxiliary bound gives vanishing on every
word. The ambient bound controls the commutators on each word by a constant
times $\delta_n$. For a word $w$, split the energy error as
\[
  (Q-I)wv_n=[Q,w]v_n+(b_n-1)wv_n.
\]
`BracketBound.laplace` controls the first term after applying $J$, and the
word bound controls the second.

For an auxiliary inner product space, `AlmostSymmetric` bounds the absolute
error in moving one operator across the auxiliary pairing by $c$ times the
product of the two auxiliary norms. `AlmostSymmetric.energyBound` derives
the energy inequality for nonnegative $c$ with $dc\le1$, where $d$ counts
the operators. Sum the pairing inequalities with second vector $T_i u$ and
apply Cauchy–Schwarz to the sum of squares term. The errors sum to at most
$\|Lu\|M$ when all $\|LT_i u\|\le M$.
