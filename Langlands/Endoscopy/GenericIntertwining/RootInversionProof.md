# Proof of the product identity over root inversion sets

The module proves `rootInversionProduct V M : RootInversionProductStatement V M`,
the identity of AGIKMS v3 Lemma A.6.2 (p. 152) stated in
`Langlands.Endoscopy.GenericIntertwining.RootInversionStatement`, for every
additive group `V` with decidable equality and every commutative group `M`.

## Setting

`P₁, P₂, P₃ : Finset V` with `P_i` disjoint from `-P_i`, write
\(R_i=P_i\cup -P_i\), and let `w₁ w₂ : V →+ V` satisfy \(w_1(R_1)\subseteq R_2\)
and \(w_2(R_2)\subseteq R_3\). For \(f\colon V\to M\) the claim is
\[
\prod_{\substack{\beta\in R_1\\ \beta\in P_1,\ -w_1\beta\in P_2}} f(\beta)\cdot
\prod_{\substack{\beta\in R_1\\ w_1\beta\in P_2,\ -w_2w_1\beta\in P_3}} f(\beta)\cdot
\Bigl(\prod_{\substack{\beta\in R_1\\ \beta\in P_1,\ -w_2w_1\beta\in P_3}} f(\beta)\Bigr)^{-1}
=\prod_{\substack{\beta\in R_1\\ \beta\in P_1,\ -w_1\beta\in P_2,\ w_2w_1\beta\in P_3}}
f(\beta)\,f(-\beta).
\]

## Proof

1. Sign dichotomy (`key`): if \(P\cap -P=\emptyset\) and \(x\in P\cup -P\),
   then \(-x\in P\) iff \(x\notin P\). It is applied to \(x\in R_1\) for
   `P₁` (`ka`), to \(w_1x\in R_2\) for `P₂` (`kb`) and to
   \(w_2w_1x\in R_3\) for `P₃` (`kc`). `negR` records that \(R_1\) is closed
   under negation.
2. The right side is split by `Finset.prod_mul_distrib` into the product of
   \(f(\beta)\) and the product of \(f(-\beta)\) over the same filter.
3. Reindexing (`hneg`): \(\beta\mapsto-\beta\) is a bijection of \(R_1\) onto
   itself (`Finset.prod_nbij'`), and since `w₁`, `w₂` are additive it carries the
   filter \(\{\beta\in P_1,\ -w_1\beta\in P_2,\ w_2w_1\beta\in P_3\}\) onto
   \(\{-\beta\in P_1,\ w_1\beta\in P_2,\ -w_2w_1\beta\in P_3\}\). So the product
   of \(f(-\beta)\) over the first filter is the product of \(f(\beta)\) over
   the second.
4. Every product is rewritten over all of \(R_1\) with `if … then f β else 1`
   factors (`Finset.prod_filter`). The inverse is moved inside
   (`Finset.prod_inv_distrib`), and both sides become one product over \(R_1\)
   (`Finset.prod_mul_distrib`), compared factor by factor
   (`Finset.prod_congr`).
5. For a fixed \(x\in R_1\), the negated memberships are replaced by negations
   of memberships using `ka`, `kb`, `kc`. The eight cases of
   \(x\in P_1\), \(w_1x\in P_2\), \(w_2w_1x\in P_3\) then close by `simp` in the
   commutative group `M`.
