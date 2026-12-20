# The parity of the mixed rank quotient

`Langlands.Endoscopy.CoTempered.mixedRank` proves
[MixedRankStatement](MixedRank.md). It computes the rank factor for the
split with $\widehat\psi'_-=\phi_{\rm GL}$ in the proof of Lemma 7.6.2
of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
p. 135. The result is the correction of Lemma 7.1.2 on p. 120, evaluated
on the extended diagonal. The weight strings and their relation to the
diagonal are hypotheses in `MixedRank.Diagonal`.

## Counting pairs across the split

Let $P$ be the multiset of infinitesimal classes of the first $m$ entries
and $N$ that of the last entry. `Fin.sum_univ_castSucc` splits the total
as $P+N$, and `Fin.sum_univ_one` gives $N$ for the singleton family.
Write $S_j$ for the multiset of classes of string $j$. The hypotheses
give $P+N=\sum_j S_j$ and $N=S_i$ for the distinguished index $i$.

The duality $D$ is involutive by `dualBasisEquiv_apply_apply` in the
ordinary case and `conjugateDual_involutive` in the quadratic case.
In `MixedRank.sign_quotient`, reversal preserves each string multiset,
so both $P+N$ and $N$ are stable under $D$. Cancelling $N$ gives
stability of $P$ without having to match individual plus entries to strings.

For a stable multiset $B$, let $r(B)$ count dual pairs and $R(B)$ collect
the fixed classes of odd multiplicity. By
[`pairCount_union`](../Parameter/PairOverlap.md), the additional pairs in
$P+N$ number $|R(P)\cap R(N)|$. Cancelling the two nonzero signs gives

$$
\frac{(-1)^{r(P+N)}}{(-1)^{r(P)}(-1)^{r(N)}} =
(-1)^{|R(P)\cap R(N)|}.
$$

Modulo two, this exponent is `overlapWeight D (P + N) N` by
`overlapWeight_add`. As $N=S_i$, `overlapParity_e` identifies the
exponent with the overlap form on the coordinate vector $e_i$.

## Evaluating the distinguished coordinate

The fields `blocks` and `gl` let `correction_ofFamily` express the
desired correction in terms of the labels $\rho_j$ and lengths $a_j$.
If $a_i$ is even, the two halves of the string contribute equally to
the overlap weight, so the exponent vanishes modulo two and the sign is $1$.

If $a_i$ is odd, its middle class is the image of $\rho_i$ under `basis`
and is fixed by $D$. By
[`overlapParity_odd_sign`](../Packet/GeneratorSign.md) the sign is
$-(-1)^k$, where $k$ counts occurrences of that class among all middle
positions. Injectivity of `basis` identifies equal classes with equal labels.
All strings with label $\rho_i$ therefore have odd length by `parity`.
Consequently `middleMultiplicity_eq` gives
$k=|\{j\mid\rho_j=\rho_i\}|$, including repetitions and all lengths.
This gives the odd case of the same correction.
