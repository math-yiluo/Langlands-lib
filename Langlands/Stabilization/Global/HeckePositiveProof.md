# Proof of coefficient vanishing on compatible families

`heckePositive` proves [HeckePositiveStatement](HeckePositive.md), the reduction of Arthur, *The endoscopic classification of representations*, Proposition 3.5.1, and Mok, arXiv:1206.0882v5, Lemma 4.3.6, to the finite leading-orbit comparison `LeadingOrbitSumsStatement` of [OrbitSums](OrbitSums.md). The proof assumes this comparison as the hypothesis of the statement and does not use a proof of it. Both parts of the conclusion follow by finite bookkeeping with sums. No harmonic analysis enters.

## Finite blocks

`PositiveCharacters.blockVanishing` proves `BlockVanishing` from `LeadingOrbitSumsStatement`. Let $R$ be an orbit block and $i$ one of its indices, with probe $p_i=\sum_b a_b\,\mathrm{ev}_{f_b}$. The vanishing identity gives

$$p_i\Bigl(f\mapsto\sum_l c_l\chi_l(f)\Bigr)=\sum_b a_b\cdot 0=0 .$$

The private lemma `OrbitBlock.eval_tsum` computes the same evaluation in a second way. For each of the finitely many tests $f_b$ the weighted terms $c_l\chi_l(f_b)$ vanish outside a finite set of indices, by the pointwise finiteness hypothesis. Let $U$ be the union of these sets and of the block. Every series at a test $f_b$ is then the finite sum over $U$, so the evaluation of the series is $\sum_{l\in U}p_i(c_l\chi_l)$. By `outside` the indices of $U$ outside the block contribute zero. For $l$ in the block, $p_i(c_l\chi_l)=c_l\,p_i(\chi_l)$, and `entries` expands $p_i(\chi_l)$ as a sum over `terms i`. After exchanging the two finite sums, each term $b$ keeps only the index $l=s(b)$, which lies in the block by `positive`. The result is

$$p_i\Bigl(f\mapsto\sum_l c_l\chi_l(f)\Bigr)=\sum_{b\in T_i}c_{s(b)}\Bigl(\prod_{q\in S}n_{b,q}\Bigr)\gamma_b .$$

Equating the two evaluations gives the equation at $i$ required by `LeadingOrbitSumsStatement`. This statement is applied with singleton fibres $i\mapsto\{i\}$, the block's indices, terms, sources, weights, factors and multiplicities, and the partial order on `Rank` installed from the block's `order` field. Its other hypotheses are the fields `positive`, `diagonal` and `triangular` of the block and the nonnegativity of the coefficients. Its conclusion at the fibre $\{l\}$ is $c_l=0$.

## Compatible families

Let $E$ be a positive expansion on a family system $A$ satisfying `Bounded`, and let $X$ be a compatible family.

* **A Hecke bound for $X$.** The coordinates with nonzero member form a finite set, by the definition of the compatible families. Each member lies in `HeckeData.space` and therefore has some Hecke bound. Taking this finite set as the active set and choosing a bound for each of its coordinates gives a `FamilyBound` that contains $X$. `Bounded` applied to it gives a finite set $K$ of indices outside which $E.\mathrm{term}\,l\,X=0$. In particular the support of the terms at $X$ is finite.
* **Finite pieces.** For every datum $e$ the series `piece e X` is the finite sum over $K$ of the terms with coordinate $e$. It vanishes unless $e$ lies in the image of $K$ under the coordinate map. So the support of the pieces lies in this finite image.
* **Regrouping.** A function supported in a finite set $S$ has sum over $S$, by `hasSum_sum_of_ne_finset_zero`. The sum of the pieces over the image of $K$ is a double finite sum. After exchanging the two sums, each index $l\in K$ appears exactly once, at $e$ equal to its coordinate. This total equals the finite sum of the terms over $K$, which is the series $\sum_l E.\mathrm{term}\,l\,X$. This gives the `HasSum` assertion.
* **Zero members.** If the member at $e$ is zero, then for every index $l$ with coordinate $e$ the integrated operator of $E.\mathrm{rep}\,l$ on the zero test is zero. Indeed, by the field `integrated` it is the integral of $0\cdot\pi(x)v=0$. Its trace `operatorTrace` is the sum of the zero diagonal entries $\langle b_j,0\rangle$ in the chosen Hilbert basis, so it is zero. Hence each term $c_l\,\chi_l(X)$ with coordinate $e$ vanishes, and so does the piece.

For the final assertion assume `Isolates` and that the sum of the pieces is zero at every family. By the regrouping, $\sum_l c_l\,E.\mathrm{character}\,l\,X=\sum_e E.\mathrm{piece}\,e\,X=0$ for every family $X$. The terms are finitely supported at each family. `PositiveCharacters.blockVanishing` applies with test space the compatible families, characters `E.character` and coefficients `E.c`. Given an index $l$, `Isolates` gives a block $R$ of type `E.OrbitBlock` containing $l$, and the conclusion is $c_l=0$.
