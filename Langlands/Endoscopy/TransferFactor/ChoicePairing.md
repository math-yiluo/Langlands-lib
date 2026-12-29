# Transport from the pinned torus

`Weil.Auxiliary.side` performs the same construction for each of the two groups in
[ChoiceExistenceProof](ChoiceExistenceProof.md). Given a conjugating isomorphism
$e$ onto $T_K$ and a relabelling $\pi$ of the pinned roots, it produces the root
pairing, its base, the dual splitting, and representatives for any compatible Weil
χ-data. This implements the transport needed for the Langlands–Shelstad
χ-embedding on a rational maximal torus.

`rootDatum` transports the root datum along the conjugation square and checks that
reindexing preserves the range of the roots and the corresponding coroots. `index`
constructs a relabelling when the transported roots are given as a finite set.
Galois compatibility follows by `galois_pairing_of_maximal` for the resulting root
datum. The base and dual splitting use the transport operations in
[DeltaIIITwoTransport](DeltaIIITwoTransport.md).

For $w\in W$ let $\sigma=q(w)$. Compare a conjugating point $h$ for $e$ with
$\sigma h$ using [ChoiceSplitting](ChoiceSplitting.md). If $\omega$ is their
relative Weyl element, the character identity is
$\omega\sigma(e^*\chi)=e^*(\sigma\chi)$. Testing on all characters and using the
perfect pairing gives the corresponding cocharacter identity
$$
  e_*\bigl(\sigma^{-1}(\omega_{\rm co}\nu)\bigr)
     =\sigma^{-1}(e_*\nu),
$$
where $\omega_{\rm co}$ denotes the coweight equivalence of the root pairing.
The pinned section acts by the pinned action. The dual Tits representative of
$\omega$ corrects it by precisely this identity. Transport the Tits predicate
along the same relabelling and lattice isomorphisms, retaining the matrix and its
membership over $1$. The resulting twists supply the input to `embedding` of
[ChoiceChiEmbedding](ChoiceChiEmbedding.md).
