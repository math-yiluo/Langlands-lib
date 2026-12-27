# Norms under enlargement of a splitting level

Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §3.8, p. 57, uses the transition of
Lemma 3.7.1 on the norm kernels. `Index.classNorm_transition` computes
the norm after this transition. If \(i\le j\) and the coefficient action
factors through \(\Gamma_i\), let \(s\) lift positions from \(i\) to \(j\)
and put \(U=\ker(\Gamma_j\to\Gamma_i)\). Then
\[
N_j(s_! f)=\sum_{k\in U} k\cdot s_!(N_i f).
\]
`Index.fiberNorm` is the linear map applied to \(N_i f\) on the right.
In particular `Index.transition_mem_ker` proves preservation of the
norm-zero condition, without any torsion-freeness assumption.

For a single position \(x\), `lift_translate` chooses for each
\(\sigma\in\Gamma_i\) a lift carrying \(s(x)\) to \(s(\sigma x)\).
It adjusts the chosen orbit representatives by a decomposition group
element, keeping the prescribed image in \(\Gamma_i\). Multiplying these
lifts on the left by \(k\in U\) enumerates \(\Gamma_j\) exactly once.
This reindexing proves the formula on a single coefficient. Summing over
the support gives the divisor formula, which computes the two sides on
any representative of a quotient class.
