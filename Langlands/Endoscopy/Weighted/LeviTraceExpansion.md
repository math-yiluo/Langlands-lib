# Three trace identities at a Levi

`LeviCoset.TraceData` packages the complex quantities needed for the finite calculation in the proof of Halleck-Dubé, *The weighted fundamental lemma for non-split groups*, Theorem 15.18. Its entries are two collections of traces, a common nonzero factor $c$, the refinement and the centre subgroups. The refining subgroup must lie in the lower original Levi subgroup $U$ so that reduction to a Levi twist is well defined. The formal result is conditional on three scalar identities. It does not construct sheaves or establish geometric point counts.

Fix an ambient Levi $L$. Write $n$ for the number of roots on its face and $k_a$ for the number in the induced node of an elliptic lift $a$. Write $q$ for the residue cardinality and $d$ for half the degree of the twisting divisor in the intended application. Use the finite indices $t,t',m'$ from `FineTraceComparison` and $b_a$ for the refined ambient index. With $K$ a function on nodes, $S_a(K)$ denotes its stable value at the induced node in the coroot tower.

* `OriginalCount` sets every coarse trace equal to $cq^{dn}J/t$.
* `TraceDecomposition` expresses the coarse trace at the class of $z$ as the sum of $q^{d(n-k_a)}\tau_s$ over the fine elliptic parameters $s$ represented by $s_Mzu$, $u\in U$. Here $a$ is the ordinary lift of $s$ and $\tau_s$ is the fine trace.
* `StableCount` sets $\tau_s=cq^{dk_a}m'S_a(K)/(t'b_a)$.

With finitely many root indices and $q\ne0$, `TraceData.expansion` proves that $J$ is the endoscopic expansion of the given rows at the indicated set of places. It first uses containment of the induced node in the ambient face to obtain $k_a\le n$, hence $q^{d(n-k_a)}q^{dk_a}=q^{dn}$. For any twist it chooses a representative and uses `twist_eq_iff` to reindex the decomposition over the fibre of the twist map. Averaging and `Refinement.comparison` then give the expansion with its usual coefficients.
