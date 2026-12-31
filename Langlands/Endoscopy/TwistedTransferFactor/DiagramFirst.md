# Descent of the splitting term along a geometric diagram

`DiagramFirstStatement` constructs the unique improved first term from a splitting frame in a simply connected group, a transfer of its torus to a geometric diagram and normalizer representatives for the Weil action. The pullback of the chart coordinate has Galois-stable twisted conjugacy class. The term is unchanged by change of frame, any other extension of the same map on the fixed subgroup, and conjugation of the aligned endoscopic element by the dual torus.

Both `NormalizerAction` and `DiagramFirstStatement` use geometric data with the [torus correspondence](../TransferFactor/ToralRelativeStatements.md). The normalizer condition involves the matrix datum and the dual chart, so it remains a separate hypothesis.

## Input maps

For the splitting frame $X$ write $T$ for its torus, $S=\ker(\theta-1)$ and $j_S:S\to T$ for the inclusion. Write $P$ for the source torus of the pinned geometric chart. The diagram $A$ comes with a torus $A.T$ presenting the connected twisted centralizer and a map $A.j$ into $P$ over the algebraic closure. A `SplittingTransfer` consists of a geometric map $f:T_{\bar F}\to P$ intertwining the twists and a ground-field map $r:S\to A.T$ with $f\circ j_S=A.j\circ r$ after base change. It also includes a bijection of the absolute root indices matching pullback of roots and pushforward of coroots and matching the $a$-values on the restrictions in the diagram's finite root set.

`NormalizerAction` requires, for each local Weil element $w$, an element in the endoscopic extension over $w^{-1}$. Its aligned matrix is a product of a torus element and a matrix commuting with the twist. It normalizes the entire dual source torus, acting after restriction along $A.j$ by precomposition with the action of $w$ on the cocharacters of $A.T$. The inverse in the projection accounts for precomposition. This tests the action on all dual points.

## Result and origin

The dual coordinate used in `SplittingFrame.IsFirst` is $s\circ f_*$. Simple connectedness and the coroot matching put $f_*X_*(T)$ in the coroot lattice. The fixed part of that lattice is where the multipliers of Kottwitz–Shelstad (4.2.1) cancel. The Weil action on the resulting character determines the Galois action by density. `CanonicalFirstStatement` then gives the first term. The invariance assertion allows the map off $S$ to change freely, provided that its restriction is the given composite through $A.j$.

This is a consequence of the argument for Lemma 4.2.A(1) with the improved invariant. Existence of the normalizer representatives, the frame and the transfer maps is a separate geometric question. The invariance assertion fixes $r$ and $A.j$ and does not compare arbitrary admissible embeddings.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §§4.1–4.2 pp. 31–33, transfer to the simply connected cover and Lemma 4.2.A, especially (4.2.1).
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §3.4 p. 7, the improved splitting term with the same dual coordinate.
