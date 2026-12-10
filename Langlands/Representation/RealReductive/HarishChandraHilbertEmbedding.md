# Proof of the Hilbert embedding theorem

`harishChandraHilbertEmbedding` proves `HarishChandraHilbertEmbeddingStatement`
for the canonical Harish-Chandra modules. Let \(T\) be the given nonzero
intertwiner from the Harish-Chandra module of \(\pi\) to that of \(\sigma\).

The proof uses the Hilbert direct sum \(\pi\oplus\sigma\). It is unitary,
and each compact multiplicity space embeds into the product of those of
the two summands by the coordinate projections, so it is admissible.
The map \(x\mapsto(x,Tx)\) takes values in the compact-finite space of
the sum and intertwines the compact action. The Lie derivatives on real
directions are the pair of the coordinate derivatives, and their complex
linear extensions give Lie equivariance. The graph is therefore a
Harish-Chandra submodule. The invariant subspace correspondence gives
invariance of its closure \(W\) under the full group and identifies its
intersection with the Harish-Chandra space with the original graph
(`topologicalClosure_map_invariant` and `topologicalClosure_map_comap_eq`).
These are the two directions of the correspondence in Knapp,
*Representation Theory of Semisimple Groups* (1986), Theorem 8.9 and
Corollary 8.10, printed p. 212.

The orthogonal projection onto \(W\) commutes with the action because the
sum is unitary. Its restriction to the first summand has a first coordinate
equal to \(c\,\mathrm{id}\) by Schur's lemma and a second coordinate \(S\)
intertwining \(\pi\) with \(\sigma\). To see that \(S\ne 0\), choose \(x\)
in the source Harish-Chandra space with \(Tx\ne 0\). The projection of
\((x,0)\) is compact-finite by equivariance, so it is in the graph and its
second coordinate is \(cTx\). If \(S=0\), this forces \(c=0\). Then
\((x,0)\) is orthogonal to \(W\), but its inner product with
\((x,Tx)\in W\) is \(\|x\|^2\), forcing \(x=0\).

The adjoint of the bounded intertwiner \(S\) is equivariant by unitarity.
Schur's lemma makes \(S^*S\) scalar, with positive real scalar because
\(\|Sx\|^2=\langle x,S^*Sx\rangle\) and \(S\ne 0\). Dividing \(S\) by the
positive square root gives the required isometric embedding.
