# Pair factors of the row quotients: proof

`rowPairFactors` proves `RowPairFactorsStatement`, the factor comparison
in Step 3 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3,
Theorem 3.4.2, p. 76. The statement concerns strictly decreasing rows of
tempered blocks. In row \(i\), the blocks \(\delta_{ia}\) are irreducible,
admissible and tempered, the real exponents \(v_{ia}\) strictly decrease, and
\(J_i\) is an irreducible quotient of the normalized product
\(I_i=\delta_{i1}|\det|^{v_{i1}}\times\cdots\). The proof has three steps. It
identifies the smooth dual \(J_j^\vee\) as a Langlands quotient of explicit
tempered data, proves both factor identities for arbitrary Langlands quotients
of tempered data, and then reindexes.

## Rows as tempered Langlands data

`rowDatum` records a row \((\delta_{ia},v_{ia})_a\) as a
`TemperedLanglandsDatum`. Its standard module is the normalized product
\(I_i\), so the hypothesis on \(J_i\) says that \(J_i\) is a Langlands quotient
of this datum.

`dualRowDatum` records the reversed row of dual blocks with negated
exponents. Let \(r\) be the reversal of the positions of a row
(`Fin.revPerm`). Position \(b\) of the new row carries the block
\(\delta_{j,r(b)}^\vee\) (`contragredientBlock` of the permuted blocks) with
exponent \(-v_{j,r(b)}\). These exponents again strictly decrease, and the dual
blocks are again irreducible and tempered: admissibility and cofinality of
compact open subgroups give irreducibility of the dual
(`SmoothRep.isIrreducible_contragredient_iff`), and temperedness passes to the
smooth dual.

## The dual of a row quotient

`isIrreducibleQuotient_contragredient_reversed` shows that \(J^\vee\) is an
irreducible quotient of the normalized product
\[
 \delta_{r(1)}^\vee|\det|^{-v_{r(1)}}\times\delta_{r(2)}^\vee|\det|^{-v_{r(2)}}
 \times\cdots,
\]
that is, a Langlands quotient of `dualRowDatum`. Its hypotheses include a
regular normalized presentation \(P\) of the row reversal at the exponents
\(v\). The proof runs as follows.

1. With the strict head assertion `temperedStandardHead`, the theorem
   `blockImage_isIrreducibleHead` says that the image of the normalized
   reversal operator at \(v\) is the irreducible head of the row product.
   Since \(J\) is an irreducible quotient of that product,
   `IsIrreducibleHead.nonempty_equiv_of_quotient` identifies \(J\) with this
   image.
2. The inclusion of the image into the reversed product
   \(Y=\delta_{r(1)}|\det|^{v_{r(1)}}\times\cdots\) (`blockImageIncl`, injective
   by `blockImageIncl_injective`) therefore embeds \(J\) into \(Y\).
3. Compact open subgroups are cofinal (`compactOpen_cofinal`). By
   `contragredientMap_surjective_of_injective_of_compact_cofinal`, the dual of
   this embedding is a surjection \(Y^\vee\to J^\vee\).
4. `twistedProductOrdinaryDual` identifies \(Y^\vee\) with the normalized
   product of the duals \(\delta_{r(b)}^\vee\) with the negated exponents
   \(-v_{r(b)}\). This is the product displayed above.
5. \(J\) is admissible (`CuspidalSupport.cuspidalEmbedding`), so \(J^\vee\) is
   irreducible by `SmoothRep.isIrreducible_contragredient_iff`.

## L-polynomials for tempered data

Let \(\pi\) and \(\sigma\) be Langlands quotients of tempered data \(d\) and
\(e\), with blocks \(d_i,e_j\) and exponents \(x_i,y_j\). Let \(L\) be a
certificate for `IsBlockPairLPolynomial` of \((\pi,\sigma)\), and \(P_{ij}\)
certificates for the block pairs \((d_i,e_j)\). Then
`eval_blockPairLPolynomial_of_temperedData` proves, with \(q\) the residue
cardinality,
\[
 L(q^{-s})=\prod_{i,j}P_{ij}\bigl(q^{-(s+x_i+y_j)}\bigr).
\]
At rank zero `IsBlockPairLPolynomial` is false, so that case is vacuous. At
positive ranks it is `IsLanglandsPairLPolynomial`. After
`IsLanglandsPairLPolynomial.saturated`, the product formula is
`IsLanglandsPairLPolynomial.eval_eq_prod_realTwists`. That theorem needs each \(P_{ij}\) to be the
Rankin–Selberg L-polynomial (`IsPadicRankLPolynomial`) of the two tempered
blocks, which `isPadicRankLPolynomial_of_tempered` supplies. An irreducible
tempered representation is the Langlands quotient of a datum with a single
block (`TemperedStrict.tempered_single_datum`). The certificate property for
these data, transported along the identifications
(`IsPadicSymmetricLPolynomial.congr_equiv`), is the Rankin–Selberg relation.

## Epsilon monomials for tempered data

`monomial_blockPairEpsilonFactor_of_temperedData` proves the same product
formula for epsilon monomials. For a monomial \(m=(c,k)\), write
\(\epsilon_m(s)=c\,q^{-ks}\) (`epsilonMonomial`). Let \(m\) and \(b_{ij}\) be
certificates of `IsBlockPairEpsilonFactor` for \((\pi,\sigma)\) and
\((d_i,e_j)\). Then
\[
 \epsilon_m(s)=\prod_{i,j}\epsilon_{b_{ij}}(s+x_i+y_j).
\]
The certificate `IsBlockPairEpsilonFactor` is defined through square-integrable
Langlands data, so the proof refines the tempered data.

1. `exists_squareIntegrableRefinement`: each tempered block \(d_i\) is the
   normalized induction of unitary square-integrable blocks \(\sigma_{ik}\)
   (`temperedBlockExhaustion`). The standard module of \(d\) is then the
   induction of the flattened family \(\sigma_{ik}|\det|^{x_i}\)
   (`yEquiv`, `refinementSourceEquiv`).
2. `QuotientImage.squareIntegrableDatum` turns these into square-integrable
   data. The flattened datum \(D\) has exponent \(x_i\) at each \((i,k)\). These
   exponents are antitone along the flattened order
   (`BlockShape.flattenOuter_mono`), and
   \(D\) presents \(\pi\). The data \(D_i\) have exponents \(0\) and present
   \(d_i\). The same construction is applied to \(e\).
3. Through `isSquareIntegrableDataEpsilonFactor_of_blockPair` (positive ranks
   and `IsLanglandsPairEpsilonFactor.saturated`), \(b_{ij}\) is the product of
   Rankin–Selberg epsilon monomials \(c_{ij,kl}\) of the pairs
   \((\sigma_{ik},\tau_{jl})\), where \(\tau_{jl}\) are the blocks refining
   \(e_j\). Likewise \(m\) is the product of
   monomials \(c_{KL}\) of the flattened twisted pairs.
4. Twisting both members by real powers of \(|\det|\) translates the spectral
   variable (`IsPadicRankEpsilonFactor.exists_twist_real`, packaged as
   `exists_isPadicRankEpsilonFactor_twist`). Uniqueness of the Rankin–Selberg
   epsilon monomial (`IsPadicRankEpsilonFactor.unique`) then gives
   \(\epsilon_{c_{KL}}(s)=\epsilon_{c_{ij,kl}}(s+x_i+y_j)\) for \(K=(i,k)\) and
   \(L=(j,l)\).
5. `epsilonMonomial_factorProduct` evaluates the monomial of a product as the
   product of the monomials. The flattened indices are reindexed by
   `BlockShape.flattenBlockEquiv` and split with `Fintype.prod_sigma`, and the
   two middle products are exchanged (`Finset.prod_comm`).

## Assembly

`rowPairFactors` applies `rowQuotientFactorization` with the reversal of every
row. This gives, for each row, a regular normalized presentation of the
reversal at \(v_j\). So `isIrreducibleQuotient_contragredient_reversed` shows
that \(J_j^\vee\) (`contragredientBlock J j`) is a Langlands quotient of
`dualRowDatum`.

For rows \(i,j\), the L-polynomial and epsilon results above are applied to
\(d=\) `rowDatum` of row \(i\) and \(e=\) `dualRowDatum` of row \(j\). The block
certificate at position \(b\) of the dual row is the given certificate for
\((\delta_{ia},\delta_{j,r(b)}^\vee)\). Write \(f_{ad}(w)\) for the factor of
\((\delta_{ia},\delta_{jd}^\vee)\) at \(w\): the given L-polynomial evaluated at
\(q^{-w}\), or the given epsilon monomial at \(w\). The factor of
\((J_i,J_j^\vee)\) at \(z\) is then
\[
 \prod_a\prod_b f_{a,r(b)}\bigl(z+v_{ia}+(-v_{j,r(b)})\bigr).
\]
Reindexing the inner product by the reversal (`Equiv.prod_comp`) and writing
\(z+v_{ia}+(-v_{jd})=z+v_{ia}-v_{jd}\) gives both identities of the statement.
