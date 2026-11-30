# Cuspidal data on a reordered relative lattice chain

Module `Langlands.BushnellKutzko.SplitTypeJacquet.ReorderedLayerData`. `E/F` is a finite
extension of nonarchimedean local fields acting on `V`,
`φ : subfieldIntegers F E ≃+* 𝒪[E]` is compatible with the inclusions into `E`, `L` is a
lattice chain over `𝒪[F]` normalized by `Eˣ`, `L_E = L.subfieldChain E` is the same chain
over the integral closure `subfieldIntegers F E`, `C = centralizerChain φ hφ L` is the same
chain over `𝒪[E]`, of period `e`, and `a` is cuspidal layer data on `L_E`:
bases of the layers over one period and an irreducible cuspidal representation
`a.factor i` of `GL_{a.rank i}` of the residue field for each layer `i`. `ϖ` is a
uniformizer of `𝒪[E]` and `σ` a permutation of `Fin e`.

## The reordered chain and its data

- `untransportBasis`: a basis of a layer of `C` over the residue field of `𝒪[E]` gives a
  basis of the same layer of `L_E` over the residue field of `subfieldIntegers F E`, along
  `layerEquivE` and `residueEquivE`.
- `reorderedTypeChain` is `reorderedLift` for the layer bases of `a` transported to `C`
  (`transportLayerData`): the chain over `𝒪[F]` whose relative jumps are those of `L`
  reordered by `σ`. `reorderedTypeChain_normalized`: it is normalized by `Eˣ`.
  `centralizerChain_reorderedTypeChain`: its centralizer chain is
  `reorderedChain C b hϖ σ`. `reorderedCentralizer_period` and `reorderedSubfield_period`:
  its chains over `𝒪[E]` and over `subfieldIntegers F E` have period `e`.
- `reorderedLayerIndex`: the layer of `L_E` that supplies the factor of a layer of the
  reordered chain; it is `σ` up to the identifications of the index sets.
- `reorderedLayerData`: cuspidal layer data on the reordered chain. At the layer `i` its
  rank, dimension, factor and cuspidality are those of `a` at `reorderedLayerIndex i`, and
  its basis is `reorderedLayerBasis` of the module `ReorderedChain`, pulled back by
  `untransportBasis`. `reorderedLayerData_factorClass`: its factor class at `i` is
  `a.factorClass (reorderedLayerIndex i)`.

## Labels

Let `finrank E V = m + 1`. `layerDatumV` of the module `LayerTransport` attaches to
cuspidal layer data on a chain over `𝒪[E]` a `HarishChandraDatum` for `GL_{m+1}` of the
residue field, whose blocks are the layers in reverse order.

- `reorderedBlockIndex`: the permutation of the blocks induced by `σ`.
  `reorderedLayerData_blockLabel`: the label of a block of the datum of
  `reorderedLayerData` is the label of the block `reorderedBlockIndex i` of the datum of
  `a`. `reorderedLayerData_labels`: the two data have the same multiset of labels.
- `exists_reorderedLayerData_separated`: if two layers of `a` have different factor
  classes, there are a permutation `σ` and `0 < j < e` such that, for
  `reorderedLayerData` on `reorderedTypeChain`, no layer before `j` has the factor class of
  a layer from `j` on.

Proof of the last statement. Two layers of `a` have the same factor class if and only if the
corresponding blocks of `layerDatumV` have the same label: an isomorphism of residue fields
transports isomorphism classes of cuspidal representations in both directions
(`factorClass_eq_of_label_comp_eq` of the module `CentralizerCoordinates` and its converse).
`exists_permute_separated` of the module `FiniteReorder` gives a permutation `τ` of the
blocks and a cut `j₀` separating the labels. Since blocks list the layers in reverse order,
the permutation of layers is the conjugate of `τ` by the order reversal and the cut is
`e - j₀`.

## Source

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993). For a split type `(K, ϑ)` of level `(x, 0)`, (8.3.2), printed pp. 290–291 (PDF
pp. 302–303), decomposes the restriction `ϑ_U` as `ϑ^{(1)} ⊗ … ⊗ ϑ^{(e)}` with
`ϑ^{(i)} = κ^{(i)} ⊗ σ^{(i)}`, where `κ^{(i)}` is the block `β`-extension of (7.2.14) and
`σ^{(i)}` is the inflation of an irreducible cuspidal representation `σ_i` of
`U(𝔅^{(i)})/U¹(𝔅^{(i)}) ≅ GL(t_i, k_E)`; each `(J(β, 𝔄^{(i)}), ϑ^{(i)})` is a maximal simple
type. The data `a` record the lattice blocks and the finite factors `σ_i` in terms of the
layers of the chain. On printed p. 291 (PDF p. 303) the split type determines the vector
`V(K, ϑ) = ((K^{(1)}, ϑ^{(1)}), …, (K^{(e)}, ϑ^{(e)}))` of equivalence classes of maximal
simple types, and two split types are called associate when these vectors differ only by a
permutation of entries. Association thus compares the full maximal simple types, including
the block `β`-extensions, and not the `σ_i` alone. (8.3.4), printed p. 291, states that an
irreducible smooth representation of `G` contains a split type if and only if it contains an
associate one. In the proof of (8.3.3), (8.3.4) is used to assume that the `σ_i` occur in
blocks, (8.3.6), printed p. 292 (PDF p. 304).

`reorderedTypeChain` and `reorderedLayerData` construct, for a permutation `σ`, the lattice
and finite cuspidal components of such a reordering. They carry no `β`-extension, and this
module does not compare the representations containing types built from them.
`exists_reorderedLayerData_separated` corresponds to the use of (8.3.6): it only asks that no
factor class occur both before and after a cut, and does not group the classes into blocks.
The book states the reordering in terms of the decomposition `V = ∐ V^{(i)}` of p. 290; the
realization by lattice chains, bases and labels of finite Harish-Chandra data is internal to
the Library.
