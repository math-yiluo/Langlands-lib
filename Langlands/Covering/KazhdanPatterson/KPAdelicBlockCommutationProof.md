# Block commutation on the number field Kazhdan–Patterson covers

`Langlands.KazhdanPatterson.kpAdelicBlockCommutation` proves
`KPAdelicBlockCommutationStatement.{u}`. In each of the arithmetic and Weil Hilbert-symbol
constructions, a lift in one block with determinant an idelic \(n\)-th power commutes with
every lift in any distinct block. The proof uses the group operations for the arbitrary
topology quantified in the statement.

## Proof

At each place, the pullback of the level cochain along `determinantEmbedding` gives an
equivalence from the level-normalized cover to the unnormalized pullback. Both cocycles
carry the same determinant twist. Composing with the inverse of `steinbergKPCocycle_equiv`
brings the lifts into Bruhat coordinates and preserves their base matrices. There the
inverse-symbol identities on the simple-root defects give the diagonal formula
`steinbergKPCocycle_diagonal`. By `ambientCrossBlockCommute_iff`, commutativity is equivalent
to \(H(\det g,\det h)^{2c+1}=1\), where \(H\) is the local pairing. If \(\det g=a^n\), then
\(H(a^n,\det h)=H(a,\det h)^n=1\) since the coefficients are in \(\mu_n(K)\).

For the adelic step, `blockShapeSingleEmbedding_coveredBlockProjection` identifies the
images of the lifts with the single-block embeddings. Evaluation at a place through
`kpNumberFieldAdeleEquiv` recovers the local coordinates of the cover projection. Evaluation
commutes with the single-block embedding and with the determinant, so an idelic power witness
gives a power witness in each completion. Choose preimages of the given lifts under the
surjective `RestrictedProductCocycleData.coverMap`. The local calculation makes those preimages
commute componentwise. The homomorphism `coverMap` then gives commutativity in the adelic
extension, and the Levi inclusion is injective. This uses the restricted product with the
supplied levels, on which the coefficient product in `coverMap` has finite support.

The local pairings in the two constructions are the same Steinberg symbol with the two
possible orders of its arguments. The skew law `SteinbergSymbol.swap` supplies both forms
of the local argument.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, §0.1, pp. 38–44, and §0.2,
  pp. 49–51, for the local determinant twist and the adelic quotient construction.
  [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
- W. D. Banks, J. Levy and M. R. Sepanski, *Block-compatible metaplectic cocycles*, §3,
  Theorem 11, pp. 156–158, for the mixed-block factor underlying the local commutator.
  [DOI 10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)
- S. Takeda, *Metaplectic tensor products for automorphic representations of* \(\widetilde{\mathrm{GL}}_r\),
  Lemma 3.1, p. 194, for the commutation on determinant-power blocks. The determinant criterion
  used here requires a power in one of the two blocks.
  [DOI 10.4153/CJM-2014-046-2](https://doi.org/10.4153/CJM-2014-046-2)
