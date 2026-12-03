# Automorphy of the finite constituents of cuspidally induced representations

`Langlands.Global.cuspidalInducedConstituentAutomorphy` proves
`CuspidalInducedConstituentAutomorphyStatement.{u, uQ}`. One irreducible automorphic
operator subquotient `Q` admits an injective intertwining map from each prescribed
finite constituent `A v` into `Q.subquotient.localRepresentation v`. The proof uses
the given cuspidal realizations and spectral presentations at arbitrary universes
`u` and `uQ`. [Statement](CuspidalInducedConstituentAutomorphyStatement.md)

## Proof

1. `CuspidalInducedFiniteTensor.assemble` forms a restricted tensor subquotient diagram from the
   prescribed local subquotients. Its sources are the normalized local block inductions
   on `LocalBlockInduced` of the components of the presentations. Their inducing actions
   agree with those of the canonical `padicObject`s in the statement. Smoothness and the
   nonzero spherical vectors of `A v` outside `S` give the reference data used by
   `TensorSubquotient.ofLocalSubquotients`. `target_isIrreducible` proves irreducibility
   of the target tensor. The presentations are assumed to have irreducible, admissible
   local components at every finite place of each block.
   [Finite tensor assembly](CuspidalInducedFiniteTensor.md)
2. `finiteReferences_hasTensorSource` starts from the smooth tensor of normalized
   local inductions with the references of the presentations. Its additive group
   and complex module are the canonical structures on the direct limit of finite
   tensor stages with these references.
   `CuspidalBlockInduction.realizedFiniteEvaluation` supplies a faithful finite
   inducing evaluation into the actual finite factors of the cuspidal realizations.
   `hasTensorSource_of_evaluationData` rewrites the parabolic covariance in the form
   needed by `exists_multiplicityTensorSource`. This embeds the finite tensor with a
   nonzero infinite carrier in the smooth block sections at parameter zero, with the
   finite, compact and enveloping actions.
   [Finite evaluation](CuspidalBlockFiniteEvaluation.md),
   [tensor source](../AdelicBlockMultiplicityTensorSource.md)
3. `presentationReferencesEquiv` uses `CuspidalBlockInduction.finiteReferencesEquiv`
   to identify the normalized source tensor with the source of the diagram in step 1.
   Outside the union of the exceptional sets the two references span the same spherical
   line and differ by a nonzero scalar. `HasTensorSource.of_equiv` transports the embedding
   by tensoring the inverse finite equivalence with the identity on the infinite carrier.
   The source carrier is nonzero because a subrepresentation surjects onto the
   irreducible target tensor.
   [Change of reference](CuspidalBlockInductionReferences.md)
4. `hasSimpleOperatorQuotientWithFiniteType_of_tensorSource` applies
   `hasSimpleOperatorQuotientWithFiniteType_of_tensorEmbedding` to select a simple
   subquotient for the full operator algebra of the smooth block sections whose
   finite restriction contains the prescribed tensor. Tensoring the finite diagram
   with the infinite carrier preserves its injection and surjection, and the target
   tensor with that carrier is isotypic for the finite action. The infinite carrier
   is supplied by the smooth section construction in step 2.
   [Simple quotient selection](../AdelicFiniteInfiniteOperatorTensor.md)
5. `blockEisensteinInjectivityReduction` combines meromorphic continuation with
   `eisensteinGenericInjectivity` to get convergence-region injectivity on
   finite-dimensional projected section spaces. Joint admissibility of the cuspidal
   realizations lets `exists_freeOperatorQuotient_of_block_subquotient` select a
   finite-rank compact projection meeting the simple quotient. Projected Eisenstein
   specialization, using Taylor coefficients after clearing poles, realizes the
   simple quotient as a quotient of an invariant subspace of stable automorphic
   functions. [Generic injectivity](../AdelicEisensteinGenericInjectivityProof.md),
   [compact specialization](../AdelicBlockCompactSpecialization.md)
6. `exists_finiteEmbedding_of_simpleQuotient` uses
   `exists_irreducibleOperatorSubquotient_of_freeModule` to express that quotient
   as `Q` with an equivalent finite adelic action. Composing with that equivalence
   embeds the target tensor in the finite restriction of `Q`. `localEmbeddings` restricts the
   embedding of the finite tensor into `Q` at each `v`, tensoring a vector of `A v`
   with fixed nonzero reference vectors in the other factors.
   [Automorphic operator subquotient](../../Automorphic/AlgebraOperatorSubquotient.md),
   [local embeddings](CuspidalInducedFiniteTensor.md)

`cuspidalInducedConstituentAutomorphy_of_eisensteinContinuation` assembles these steps.
The final theorem applies it to `Langlands.Global.eisensteinMeromorphicContinuation`.
[Continuation proof](../AdelicEisensteinContinuationProof.md)

## Provenance

The finite tensor diagram implements the direction of Langlands' Lemma 1 that builds a
constituent from prescribed local constituents. The compact projection and Taylor
specialization implement the constituent-to-automorphic direction of Proposition 2,
given in Getz–Hahn as the first assertion of Theorem 10.7.1. The proof uses the
Fréchet-valued continuation and the finite-dimensional injectivity formulation of
Bernstein–Lapid for the analytic inputs.

| Registered source | SHA-256 | Locators |
|---|---|---|
| `langlands-1979-notion-automorphic-representation` | `3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5` | *On the notion of an automorphic representation*, Lemma 1, printed p. 203 (Corvallis Part I PDF p. 198), Proposition 2, p. 204 (PDF p. 199), and its proof through Lemmas 7–9, pp. 205–207 (PDF pp. 200–202) |
| `getz-hahn-2024-automorphic-representations` | `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507` | *An Introduction to Automorphic Representations*, Theorem 10.7.1 and the following description of the local constituents, printed pp. 286–287 (PDF pp. 298–299) |
| `bernstein-lapid-2024-meromorphic-continuation-eisenstein-published` | `6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268` | *On the meromorphic continuation of Eisenstein series*, Theorem 2.3(1), printed p. 191 (PDF p. 5), formula (8.4), p. 225 (PDF p. 39), and the Corollary of §8.6, p. 226 (PDF p. 40) |
