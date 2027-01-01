# Galois transport for the conjugated projection

Let $A$ be a `PinnedProjection` with conjugator $m$, root bijection $e$,
cover projection $\pi$ and coefficient isomorphism $\varphi:E\simeq_F K$.
For $\sigma\in\operatorname{Aut}_F(K)$, write
$\tau=\varphi^{-1}\sigma\varphi$. The equivalence `geometric` identifies
rational points of the group after base change to $E$ with $K$-points of
the original group. Under this equivalence `defect` is
$\pi(m\sigma(m)^{-1})$.

Suppose the source splitting is rational and $\tau$ preserves the target
base. Write $s$ and $t$ for the actions on source and target root indices.
`permutation` exhibits a `CorootPermutation` for the defect, taking
$t(e(i))$ to $e(s(i))$. Indeed, applying $\sigma$ to the conjugated
projection changes its conjugator to $\sigma(m)$. Conjugating the result
by the defect restores $m$. Apply this identity to the source coroot
at the unit $\sigma^{-1}(\varphi(u))$ for each $u\in E^\times$ and use
Galois transport of cocharacter values. Both ways of matching the indices
preserve positivity. If $E$ is algebraically closed, `CorootPermutation.fixed`
therefore proves $e(s(i))=t(e(i))$ in `galois`.

`central` further assumes preservation of the target pinned vectors and
invariance of the integer scalings under $\tau$. Rationality transports
the source normalized unit points. On the target side the coefficient
transport of a simple root point is computed by `point_simpleRootPoint`,
and `lineConjugate_pos` identifies the conjugated line using the scaling
hypothesis. The comparison at one thus makes the defect fix a nonidentity
point in each simple root subgroup. `CorootPermutation.central` gives
centrality, which transports back through `geometric` to the projected
point over $K$.
