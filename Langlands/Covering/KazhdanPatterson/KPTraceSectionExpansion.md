# Fourier expansion of the determinant-restricted regular pair

`KPTracePlace.sectionExpansion` proves `SectionExpansionStatement` for a trace place with normalized integral splitting and cover degree prime to the residue characteristic. Choose any unit of the field $u\in F^\times$ of valuation less than one in the multiplicative convention, and any strictly decreasing integral weight $w$. Use `sectionPair` at the diagonal with entries $u^{w_i}$.

Let $I$ be the congruence subgroup for the singleton block shape, $v=\mu(I)$ and $Q=F^\times/(F^\times)^n$. For a multiset $M$ of tuples, let $S(M,w)$ denote `kpCellCharacterSum`, which adds the values of the tuple characters with multiplicities. The two trace formulas are

* $v S(M_\pi,w)$ for any admissible ordinary representation $\pi$, with $M_\pi$ given by `kpCellExponents`,
* $v |Q|^{-1} S(M_a,w)$ for each genuine term $a$, where `sectionExponents` adds the multisets `kpSectionCellExponents` for the twists of $a$ by all characters of $Q$ pulled back along the projected determinant.

The volume $v$ is nonzero. These are values of the distributions on the two tests, before any further trace comparison factors.

## Derivation

`kpRegularCell_expansion` gives the ordinary formula. For the covering side, `Clifford.sum_characters_apply` expresses the determinant restriction in `powerCut` by a character average. Each pulled back character has open kernel and is trivial on the coefficient group. Its twist therefore remains admissible and genuine. `Character.distribution_twist_weightedTest` moves each character from the test to the representation. In `kpSectionCell_expansion` the order of the coefficient group cancels the inverse order in `powerCut`. The projection is injective on the compact open lift of $I$ and maps it onto $I$, so `kpSheetVolume` identifies the remaining volume with $v$. Additivity of the tuple sum combines all the multiplicities without identifying isomorphic twists.
