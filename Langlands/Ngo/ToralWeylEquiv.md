# Transport of Weyl groups

For an isomorphism $e:P\to Q$ of root data,
`Langlands.Ngo.toralWeylEquiv e` is the group isomorphism
$W(P)\simeq W(Q)$ induced by conjugation. This auxiliary construction is for
transport of the split quotient and its symmetries in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §§1.1 and 1.10, printed pp. 8–9 and 20. It works
without a choice of bases or a characteristic hypothesis. Each root index type
and each lattice can lie in its own universe. This generalizes the
same-universe construction of `Langlands.GroupScheme.rootDatumWeylGroupEquiv`.

Conjugation $w\mapsto e w e^{-1}$ on the full automorphism groups is
multiplicative, as one checks on weights by faithfulness. By
`RootPairing.Equiv.weightEquiv_reflection` it takes the reflection for $i$ to
the reflection for $e(i)$. Induction on Weyl group elements therefore allows
restriction, and conjugating by $e^{-1}$ gives the inverse. The lemma
`toralWeylEquiv_smul` gives $e(w x)=(e w e^{-1})e(x)$ on the character
lattice. Applying this identity to weights in the image of a composite gives
`toralWeylEquiv_comp`, the composition law for transport.
