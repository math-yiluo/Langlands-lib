# Which finite localizations inherit packet unitarity?

`LocalizedUnitarityStatement` specifies the domain of the local unitarity stage in the coordinates of [extended parameters](ExtendedParameters.md). It also constructs the smooth models needed in the finite part of [adelic models](../GlobalPacket/Exhaustion/AdelicModels.md) on that domain. This is a deduction from the local theorem in the normalization of [the packet table](LocalPackets.md).

Fix the finite-place index $G$, the local system $L$ and comparisons $C$. Assume `(L.claims C).UnitaryStage G`. For $x$ in `G.PlusParam`, the following are equivalent.

* The restriction to the Weil group has relatively compact image, expressed by `WeilBounded x.val`.
* There exists $\psi$ in `G.Param` with `G.boundedInclusion ψ = x` and the following model property. Given a topological group isomorphism from a place group $H$ to the table group and a bijection from $J$ to the occurrences at $\psi$, every $b\in J$ has a nonzero admissible unitarizable `SmoothModel` on $H$. Its action is irreducible. Transported back to the table group, it is equivalent to the chosen model of a label $\sigma$ exactly when $\sigma$ is the label of the corresponding occurrence.

The condition concerns the Weil group only. It allows nontrivial Arthur and Deligne factors. The reverse implication uses the specified lift of $x$. Unitarizability of an independently constructed representation alone would give no such lift. Repetitions retain their separate indices, and the conclusion precedes any global character selection.

## Use in a global packet

At each finite classical or nonsplit unitary place one needs the actual localization in these coordinates, including the embedding convention, and identifications with this group and occurrence table. The application must verify that its labels, pairings and any orbit convention agree. For a connected group obtained by restriction from a disconnected one, restriction and decomposition require a separate argument. The theorem supplies neither an identification from abstract component maps alone nor the spherical fixed-space conditions `line` and `zero`. Infinite places and the split unitary singleton require their own models.

Arthur, *The Endoscopic Classification of Representations*, pp. 43–46, (1.5.1)–(1.5.5), uses an enlarged local range in the global theorem. The condition defining $\Psi^+_{\mathrm{unit}}$ on the general linear side concerns the general linear representation. For the corresponding induced classical representations, irreducibility and unitarity together are stated as Conjecture 8.3.1 on p. 472. Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, pp. 32–35, gives irreducible unitary members in Theorem 2.5.1(a) for $\Psi$, then uses full parabolic induction in $\Psi^+$ on p. 33, where irreducibility and unitarity can fail. His split case is specified separately on that page.

Thus for an unbounded localization, constructing `LocalModels.fin` on all occurrences requires independent unitarizability of the actual models, with irreducibility separately justified wherever used. A realization for selected constituents only would require a construction indexed accordingly. The same global exhaustion being deduced cannot serve as its own input.
