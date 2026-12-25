# Completing the Weil labels on one row

The theorem `starRowBasis` proves `StarRowBasisStatement` of the module
`Langlands.Endoscopy.CoTempered.StarRowBasis`, with the same hypotheses and
universe parameters. The statement is an internal reduction for the Jacquet
rows in the proof of (⋆) in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups* (arXiv:2410.13504v3), §§7.2–7.6.
The argument below is a relabelling: it uses no representation theory.

## Extending an embedding on finitely many labels

The private lemma `completeOn` says: given a bijection `e : W ≃ Y`, an
embedding `b : W ↪ Y`, a point `x : W` and a family `label : I → W` over a
finite type `I`, there is a bijection `a : W ≃ Y` with `a x = b x` and
`a (label j) = b (label j)` for every `j`.

Let `F` be the finite set consisting of `x` and the values of `label`. The
restrictions of `e` and `b` to `F` are injective, so
`Equiv.Perm.exists_extending_pair` gives a permutation `σ` of `Y` with
`σ (e z) = b z` for `z ∈ F`. Take `a = e.trans σ`.

## The proof of `starRowBasis`

Fix the data of the statement, the equivalence `W ≃ A.P.Label`, the
hypothesis on surjective embeddings and a packet case `c` in the domain
`starScope L G (A.domain …)`, with `h` and `co`.

1. *A bijection onto the Weil basis at `c`.* Membership of `c` in
   `A.domain` contains `StarCommonField.Fixes`, whose first clause says that
   the place of the case is `A.P`. Rewriting the given equivalence along this
   equality gives an equivalence from `W` to the label type at the place of
   `c`, which is the codomain of the embedding `c.blocks.basis`.

2. *Completing the embedding.* Apply `completeOn` to this equivalence, the
   embedding `c.blocks.basis`, the label `c.X.block` of the GL constituent
   (the field `gl` of `StarCaseRealization`) and the residual block labels
   `c.blocks.label`. The result is a bijection `a` that agrees with
   `c.blocks.basis` on all these labels.

3. *A case with a surjective basis.* The realization `R` is `c.blocks` with
   `basis` replaced by `a` and with the only two fields that mention the
   basis rewritten along the agreement: `gl` (the constituent of `ρ` is still
   the image of `c.X.block`) and `weil` (the image of `label j` is still the
   base of block `j`). The labels, block models, dimensions, multiplicities
   and sign values are unchanged. Let `c'` be `c` with `blocks := R`. Its
   basis is surjective, so the hypothesis gives `StarRowInputs` for `c'` at
   the same `h` and `co`, which only refer to the unchanged presentation.

4. *Returning to `c`.* The components of `StarRowInputs` and of the
   structures inside it do not involve the basis of the realization; they
   refer to it through fields such as the residual block labels, which `R`
   and `c.blocks` share, and the two rewritten fields are proofs. So each
   component for `c'` also has the type required for `c`, and the inputs are
   transferred by rebuilding every structure from the same components. The
   parabolics, the Jacquet table, `previous`, the class embedding `basis`
   and the conditions `fixed` and `middle` are kept, and the exchange is
   rebuilt from its components. Given a swap `Z` on `c.blocks`, the swap
   `Z'` on `R` with the same components (same infinitesimal data, Aubert
   row, duality, occurrence and generators) is fed to the lifts of the
   inputs for `c'`. The first witness of the resulting `StarBranchInputs` is
   used as it is; the other fields are rebuilt from the same components: the
   initial table inputs with the ordinary row and the same-table comparison,
   the even and odd lifts `JacquetLiftA` and `StarLiftB`, and the mixed lift
   `StarLiftC` with its comparison.

The componentwise reconstructions are checked by definitional unfolding,
which is why the proof raises `maxHeartbeats` to a finite bound.
