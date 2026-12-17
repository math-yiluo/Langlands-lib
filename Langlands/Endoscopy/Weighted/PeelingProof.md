# Removing a set of places by triangular cancellation

`Langlands.Endoscopy.Weighted.peeling` proves `PeelingStatement` from
[LeviSplitting](LeviSplitting.md). Write $V=V_1\sqcup V_2$ for the given
partition, with $V_1$ retained and $V_2$ removed. Let $M=\bot$ in the finite
partially ordered set of Levi indices. We assume two splitting formulas

$$
J_V^L=\sum_A\sum_B k_1(L,A,B)J_{V_1}^A J_{V_2}^B,\qquad
S_V^L=\sum_A\sum_B k_2(L,A,B)S_{V_1}^A S_{V_2}^B.
$$

Both real kernels are triangular. In row $L$ they equal one at $(L,M)$,
and every other nonzero entry has $A<L$. For rational scalars $c_L$ assume
$k_1(L,A,B)c_Ac_B=c_L k_2(L,A,B)$ for all triples. Given $J_U^L=c_L S_U^L$
for every $L$ and both $U=V,V_2$, and given $J_{V_2}^M\ne 0$, we prove the
comparison for $U=V_1$.

## Proof

Use well-founded induction on $L$. For any $A,B$, the comparison on $V_2$
and the coefficient identity embedded into $\mathbb C$ give

$$
k_1(L,A,B)\,(c_A S_{V_1}^A)\,J_{V_2}^B
= c_L\,\bigl(k_2(L,A,B) S_{V_1}^A S_{V_2}^B\bigr).
$$

This is `transport` in the proof. For $A<L$, the induction hypothesis
identifies the parenthesized factor on the left with $J_{V_1}^A$. If
$A\nless L$ and $(A,B)\ne (L,M)$, triangularity forces both coefficients
to vanish, even when $A$ and $L$ are incomparable. Thus the two summands
in the comparison on $V$ agree away from $(L,M)$.

Expand that comparison by the splitting formulas and distribute $c_L$
over both sums. Apply `Finset.sum_eq_sum_iff_single` first to cancel the
rows with $A\ne L$, then within the remaining row to cancel the terms with
$B\ne M$. Both kernels take value one at the surviving pair. Combining
the resulting equality with `transport` at $(L,M)$ gives

$$
 J_{V_1}^L J_{V_2}^M
 = c_L\,\bigl(S_{V_1}^L S_{V_2}^M\bigr)
 = (c_L S_{V_1}^L) J_{V_2}^M.
$$

Cancel the nonzero right factor $J_{V_2}^M$. This same argument covers
$L=M$, where there are no smaller indices. It allows $c_L=0$ and uses
finiteness only for the Levi indices.

## Relation to the weighted fundamental lemma

The induction is common to Lemmas 16.15 and 17.17 of C. Halleck-Dubé,
*The weighted fundamental lemma for non-split groups*
(`halleck-dube-2611-26750-v1`, SHA-256
`c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`).
In the ordinary case (pp. 154–155), formulas (16.2.2) and (16.2.4) use
the same kernel $d$ and $c_L=1$. In the paired case (pp. 179–180), index
corresponding Levis together and use the two stable kernels from (16.2.3).
Definition 17.15 gives the direction of the comparison and Lemma 17.18
gives the coefficient identity. The splitting laws, coefficient identity,
comparisons on $V$ and $V_2$, and nonvanishing on $V_2$ are hypotheses of
this algebraic implication.
