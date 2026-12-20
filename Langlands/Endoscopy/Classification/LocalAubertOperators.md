# Aubert operators on the groups of a packet table

This module combines rational Aubert duality with change of group to realize the connected part of the construction in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, §4.4, pp. 88–89 and §5.4, pp. 102–103. The packet interface and the comparison of the two class formulas are internal.

## A connected group

Let $D$ be a rational chart over a nonarchimedean local field $k$. Write $G(k)$ for its group of points, $T$ for its maximal split torus and $e:G(k)\simeq L$ for a topological group isomorphism. Assume the distinguished subgroup of $L$ is all of $L$. Push the packet test measure forward along $e^{-1}$ to obtain `pointMeasure`. With that Haar measure, `change` identifies the measured groups and their distinguished subgroups. `atGroup` transports the rational models to $L$. The transport theorem and the rational character computation give `atGroup_computes` for each irreducible label $\pi$ of $L$.

Write $c(\pi)$ for `pointClass`, the finite-length Grothendieck class of the pullback along $e$ of the chosen representative of $\pi$. Write $\pi^\sharp$ for the transported dual and $I$ for the standard support of the transported label on $G(k)$. For the canonical alternating operator $A$, `atGroup_class` gives
$$
 A c(\pi)=(-1)^{|I|}c(\pi^\sharp).
$$
The proof identifies the pullback with the model of its isomorphism class. It then uses preservation of the dual label and the rational class theorem.

Let $r$ be the split rank of $T$ and $S$ the simple relative roots. The central-direction dimension formula gives $|S|\le r$. Since $|I|\le |S|$, the exponent $(r-|S|)+(|S|-|I|)$ has the same parity as $r+|I|$. By `atGroup_rank` this exponent is the rank of the rational character group of the standard Levi $M_I$. Thus `atGroup_signed_class` gives the adjusted formula
$$
 (-1)^r A c(\pi)=(-1)^{\operatorname{rank}X_k^*(M_I)}c(\pi^\sharp).
$$

## The family

`PacketTable.Operators` assigns a chart and isomorphism to each connected group of the table and an `AubertModels` structure to each full even orthogonal group. The table supplies the distinguished-subgroup condition in the connected case. `Operators.models` selects the appropriate models for every group. `Operators.computes` requires the two character comparisons on the full orthogonal groups. For an Aubert family whose duality is the one built from these models, `Operators.virtual` deduces the virtual character comparison on every source packet in its range by applying `virtual_of_models`.
