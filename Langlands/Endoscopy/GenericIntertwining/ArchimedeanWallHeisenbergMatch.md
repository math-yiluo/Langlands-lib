# Matching the short unitary ray with the special unitary model

Let a pinned path with linear dual group have unitary twist and injective initial level. Take a bounded parameter, real field exponent one, a reversal-fixed index $j$ and an index $i<j$. Let $\beta$ be the restricted coordinate at $i$, $d$ its degree and $\alpha$ its ray. For a compact label $l$, `unitarySplit` is the split differential of $y=e_i-e_{i^{\mathrm{rev}}}$ transported to the chamber of $l$. Write $J_l$ for this vector and $H_l$ for the axis of the fine angular spectrum at $l$.

`unitary_split_axis` proves
$$
2d H_l(\alpha)=J_l,\qquad 2d H_l(-\alpha)=-J_l.
$$
Indeed $y$ lies in the split center and restricts to $2\beta$. This is a supported weight on the same ray, with degree $2d$. Apply [the cocharacter axis formula](ArchimedeanCorootAxis.md) to $y$ and use the fact that ordering the spectral terms leaves the axis unchanged. Negation of the direction negates the axis.

`unitary_mixed` takes labels $l,r$ and **assumes** a [matrix realization](ArchimedeanWallHeisenbergRealization.md) for the ratio of their lifts at $J_l$ for $\alpha$ or at $-J_l$ for $-\alpha$. In either case the input phase weight $m$ is read at $i$ from the angular plane character. The theorem gives the multipliable alternative of `Wall.MixedRootWithHeisenberg` with the actual graded axis and fine blocks for that direction. This is an internal step in the comparison with the same-Levi normalizer of AGIKMS, Appendix A.6, p. 151.

The [two oriented spectra](ArchimedeanWallHeisenbergFibre.md) have central parity $\varepsilon$ and respective angular weights $m,-m$. The Weil bracket gives evenness of $m+1-\varepsilon$. Subtracting $2m$ gives the required evenness for the negative direction. There [reflection of the realization](ArchimedeanWallHeisenbergConjugation.md) changes the phase weight while retaining the given signed split vector. In either direction `Realization.rootData` now applies with degree $d$.
