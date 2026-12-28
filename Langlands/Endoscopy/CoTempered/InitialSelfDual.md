# Conjugate self-duality of the lines at exponent zero

`InitialSelfDualStatement` is a consequence of the field and packet coordinates used for the almost supercuspidal calculation in AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2(2), printed pp. 122–124. In the reflection of Jacquet operators the exponent zero stays fixed. To retain the same representation there, one also needs the underlying line to be fixed by conjugate duality.

Fix a scalar packet case $c$, field models for its place and table labels $L$. For every tempered occurrence of good parity assume that in some compatible Weil coordinates the labels admit `TemperedBlockLabels` for the basis of $c$. Write $t_b$ for the character of the representative of the basis class named by $b$. Write $\theta$ for the action on the Weil group given by the lift of the case, with the identity action for no lift. The relation `InitialDualTrace` from $b$ to $b'$ means

$$t_{b'}(w)=t_b(\theta(w)^{-1})$$

for all Weil elements. If $b$ is the marked label or occurs at any length in any of these packet occurrences, then this relation holds exactly when $b'=b$.

For any table Jacquet data $D$ over a topological field $E$ and any bicontinuous field automorphism, let $\phi_n$ be `AubertLevi.dualAction` in rank $n$. Assume `D.AttachedRank att` and compatibility of the attachment in the following sense. For every representation attached to any label $z$ in rank $n$, its pullback by $\phi_n$ is attached to some label $z'$ related to $z$ by `InitialDualTrace` from $z$ to $z'$. Then for every representation attached to the specified $b$ in rank $D.\mathrm{rank}(b)$ the pullback is equivalent to that representation. The compatibility with the correspondence is a hypothesis.
