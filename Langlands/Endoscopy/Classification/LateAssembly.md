# Assembling a late globalization

`LateAssemblyStatement` reduces construction of the data in [LateGlobalization](LateGlobalization.md) to simultaneous simple lifts, local auxiliary tables, and local generation. It is a conditional version of the combination of simple pairs in Arthur, *The Endoscopic Classification of Representations*, Proposition 7.2.1, pp. 396–400, and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, Proposition 8.3.1, pp. 236–238. It uses an extra sufficient separation condition on the auxiliary choices.

## The simple pairs

Let $B$ be a packet table and $x$ a key. Write $I$ for the good occurrences. `factorRank` and `factorLength` read $m_j$ and $n_j$ from `Catalog.lDim` and `Catalog.arthurDim`. `IsFactor` compares the dimension and plus class of the table block with the tensor product of a specified local Langlands representation and the length-$n_j$ Arthur factor.

`PacketTable.SimpleLifts` supplies a coefficient number field $E$, an involution $c$ (nonidentity precisely for the unitary family), a finite place, a component function, and a distinguished index `first` in $I$. It requires `Presents` at the key and faithfulness of the assignment of block labels on this list. For each $j$ it supplies an irreducible tempered Langlands representation giving the factor and a `FixedClass c` of rank $m_j$ with the specified component. The irreducibility condition of `Tempered.WeakGlobalization.IrreducibleLocal` includes the Deligne action. `FixedClass` records an actual unitary cuspidal class with the prescribed contragredience after pullback.

`SimpleLifts.entry` pairs this class with $n_j$. `blocks` uses the finite image of `entry` as the support of a `GlobalPacket.Blocks`. The map `index` sends $j$ to that element of the support. The component functions are supplied in the convention of `GlobalGL.Components`. Establishing their arithmetic interpretation requires separate local and global input.

## Auxiliary conditions on the same places

`SimpleLifts.Places` gives a nonempty finite set of places of $E$ distinct from the distinguished place and each other. Each has an `AuxiliaryPlace` for this particular sum. Its `TameAt` condition requires distinct table blocks **within each parent**. It requires a factorization of each local block with irreducible bounded Langlands part trivial on the Deligne group and on a designated wild inertia subgroup. The Langlands part has dimension at most two in the ordinary cases and one in the unitary case. Identifying the supplied subgroup with wild inertia and proving tameness of the unitary extension are external requirements. These tests model the local shape of Arthur 7.2.1(iii)(a) and Mok 8.3.1(ii)(b).

For the simple case of Arthur Lemma 7.3.2 (pp. 405–406), the proof uses the first assertion of 7.2.1(iii)(a) to exclude induction from the maximal Levi. With one parent the distinctness condition in `TameAt` applies to the entire auxiliary list. The argument with the duality operators and the nonvanishing and stable trace identities are separate. In the composite case the lemma uses nonvanishing for a smaller factor. Mok (8.4.1) invokes the conditions of 8.3.1(iii). With multiplicities one the extra condition (iii)(b) concerns the simple endoscopic datum.

`UniqueParity` requires that every representative of the auxiliary key's class admit only `Index.standardParity` whenever it admits a parity for `Index.standardAction`. The signs are $-1$ for `.oddSO`, $+1$ for `.sp` and `.evenO`, and $(-1)^{N-1}$ for the standard unitary embedding, with the conjugation of `Index.quadraticAction` in the unitary case. `Places` requires the test somewhere and, for the unitary case, everywhere in the auxiliary set. This is a sign test motivated by (iii)(b). Its relation to equivalence of endoscopic data, including the choice of an embedding character, is separate.

`AuxiliaryPlace.Isolated i` means that some occurrence over parent $i$ has a singleton isomorphism class in the whole auxiliary list. For every $j$ other than `first`, `Places.isolated` requires at least $2^{|I|}-1$ places where both their parents have such occurrences. Different pairs may use different sets. This quantitative hypothesis allows other coincidences. It is **additional** to the conditions in the cited propositions. In particular the prescriptions of Arthur (7.2.6) alone need not isolate two rank-one blocks simultaneously. A different choice or a weaker sufficient criterion may be needed there.

`Places.LocalGeneration` specifies generation and containment of the identity for the designated positive occurrences on the local component subgroup. These are the conclusions needed from Arthur Lemma 7.1.2(a) and Mok Proposition 8.2.4(a) once their hypotheses and the packet interpretation have been established. The formal hypothesis concerns only local characters.

## Conclusion and scope

For `LocalSystem.GlobalCase`, given these inputs, `LateAssemblyStatement` asserts the existence of an `Assembly`. It gives the distinguished match with parent map `index`, the degree, ellipticity and self-duality in `GlobalGL` for `fixedData c`, failure of `GlobalGL.Generic`, the local `Conditions`, and the detection bound `large`. `Assembly.globalization` builds the corresponding `PacketTable.Globalization` with these same places, blocks and packets. This lets the character calculation use precisely the set on which the additional tests hold.

The second clause specializes to `Index.mixedPlane` for `oddSO 2` under `DistinctGood` and records failure of both temperedness and co-temperedness. There are no additional rank exclusions in the implication. Its hypotheses include an occurrence and all specified lifts and auxiliary choices even in low rank.

The arithmetic existence of these simultaneous inputs is outside this implication. In particular it leaves open the completions, component correspondence, target group and determinant conditions, global type of the cuspidal classes, Mok embedding data, archimedean general position and ramification away from the specified places. Neither the local generation theorem nor the stable comparison is deduced here.
