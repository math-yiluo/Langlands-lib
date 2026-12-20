# A growth test along a single coordinate

For a coordinate $k$, a signed speed $a$ and a real rate $r$, `gramGrowth k a r`
is the submodule of kernels satisfying
$$
 |G(y-at e_k,z-at e_k)|\le M_{y,z}\exp(rt)\qquad(t\ge0)
$$
for every starting pair $(y,z)$. `heightStep k t` is $t e_k$.
`evaluatedGramGrowth s k a r` adds the span of kernels with a separating
translation at $s$ as defined in `GeneralLinearResidualGramDifferences`.

If $G(y,z)=\langle v(y),v(z)\rangle$ and a fixed vector evaluates $v(y)$
at the height character of $s$, then `slope_le_of_evaluatedGramGrowth` gives
$2a\operatorname{Re}(s_k)\le r$ under the enlarged growth condition.
The starting bound is stable under independent translations in both
arguments and hence under `gramDifference`. For the finite sum of separated
kernels the proof uses the difference eliminating each term and rescales
the evaluating vector as in `evaluation_of_separating_shifts`. For the
resulting family, Cauchy–Schwarz and the growth estimate with both starting
points zero bound $\exp(2at\operatorname{Re}(s_k))$ by a constant times
$\exp(rt)$. The elementary inequality $1+x\le\exp x$ then gives the claim.
