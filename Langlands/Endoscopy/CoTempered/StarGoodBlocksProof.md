# Proof of the good-parity realization

`starGoodBlocks` proves [StarGoodBlocksStatement](StarGoodBlocks.md). It gives the
block coordinates used in AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, after the good-parity reduction of Lemma 7.1.1
(pp. 119–120) and in the notation of Lemma 7.2.3 (p. 125). The source is
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The proof starts with the marked packet occurrences in `StarKeyData`, the
tensor presentations and comparisons in `StarGoodBlocks`, and the character
criterion `BlockTraceCatalog`.

## Labels and degree

Evaluating the Deligne tensor formula at the identity and fixing a diagonal
index in that factor recovers each entry of the distinguished Weil representation
as a continuous function. Irreducibility gives a single constituent. Applying
the inverse of the given naming equivalence to its class gives the distinguished
label, and its rank gives the GL dimension.

For each inducing occurrence \(j\), the same inverse equivalence names the
Weil class of its block. Its rank is the catalog dimension of the first factor.
Writing \(d_j\) for the Arthur length and \(\rho_j\) for this Weil factor,
the empty bad part reduces the catalog degree to
\(\sum_j \dim(\rho_j)d_j\). The degree identities of the packet table and
`StarKeyData` identify this sum with `D.factors.n`. Every occurrence contributes,
including repetitions.

## Packet values on repeated blocks

Triviality on the Deligne factor makes the first factor independent of its
Deligne argument, so its trace agrees with that of the restriction to the
norm graph. In `block_trace`, summing the tensor formula over the two diagonal
indices gives the product of the trace on a representative of the Weil class
and the trace of the Arthur factor. Equal labels and lengths therefore give
equal block characters in the common Weil coordinates. `BlockTraceCatalog`
then identifies the catalog blocks.

By `GoodFamily.gen_eq` their generators coincide in the component quotient.
Applying the pairing at the inducing occurrence proves `same_value`. Hence
choosing any matching occurrence defines one function of label and length
with the correct value at every occurrence. The proof takes the value one
for absent pairs. For each occurring pair with the distinguished label,
the singleton constituent calculation verifies the hypothesis of the
given type comparison, which yields the parity test. These data form the [realization](StarRealization.md)
with the original labels and the embedding of the given equivalence.
