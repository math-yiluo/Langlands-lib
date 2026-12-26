# Recovering stable counts on the coroot tower

This module implements the finite inversion argument motivated by the proof of Halleck-Dubé, *The weighted fundamental lemma for non-split groups*, Theorem 15.17. It derives `StableCount` of `LeviTraceExpansion` from ordinary counts and decompositions for trivial endoscopic data on a family of subsystems. The traces and those two geometric inputs are supplied as hypotheses.

Fix trace data at a Levi $L$ as in `LeviTraceExpansion`. Denote its refining subgroup by $A$, the lower endoscopic Levi subgroup by $V$, the endoscopic Levi centre by $M'$, and the common upper group by $W$. For a node $P$ let $Z_P$ be its fixed centre. The node is `Eligible` if it is admitted at $L$, contains $A$ in its centre and $[Z_P:A]$ is finite. If the coset is admitted, this holds for every initial elliptic lift by the tower law. It persists for every elliptic child because centre inclusions and finite indices compose. The identity child retains its parent, and admission of proper children follows from the closure of the given rows.

`NodeTraces` requires $A\le V$, a fine trace $\tau(P)$ depending only on the subsystem and agreeing with the fine traces at initial lifts, and coarse traces for the twists in $M'/V$ at each node. Write $m'=[M':V]$, $t'=[W:V]$ and $k_P=|P|$. Assume for each eligible $P$ that

* `Ordinary` gives the common coarse trace $c q^{d k_P}K(P)/t'$ for the given ordinary function $K$.
* `Decomposition` writes the coarse trace of $zV$ as a sum over the fine elliptic classes represented by $zu$ with $u\in V$. The summand for a class with child $Q$ is $q^{d(k_P-k_Q)}\tau(Q)$.

For finite root index set and $q\ne 0$, the proof uses the normalization
$$b(P)=\frac{c q^{d k_P}m'}{t'[Z_P:A]},\qquad S(P)=\tau(P)/b(P).$$
The lift at each node is full by `LeviFace.lifts_full` in [StableFaces](StableFaces.md). The scalar $b(P)$ is nonzero on eligible nodes by the index hypotheses. For the trivial datum at $P$ we use $V$ on both Levi sides and $A$ in the ambient quotient. `NodeTraces.reconstruct` regroups the decomposition over the twist fibres, then applies the refined comparison to $S$. The power factors agree by $Q\subseteq P$, and the normalization restores $\tau(Q)$ on each child. This yields $K(P)$ as the full trivial expansion of $S$.

Finally `CorootSystem.stable_of_reconstruct` identifies $S$ with the stable recursion of $K$ on this closed family. Multiplying by $b(P)$ at the initial nodes proves `NodeTraces.stableCount`.
