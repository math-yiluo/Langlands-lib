# Character exclusion for real translation layers

`realSegmentTranslationLayerExclusion` applies the numerical argument of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §I.7, pp. 631–633, to the ambient characters in `RealSegmentTranslationLayerCharacter`.

Let $v,v_0$ index the tensor of $m$ copies of the exterior power of degree $p$ and its dual. Reindex the real parts of the block scalar minus $\rho$ as four strings of step $-1$ and lengths $r,s,s,r$, with positive $r,s$. The reindexing may include extra parameters with zero weight on both sides. The heads are
$$
b+t+m,\qquad b'+u+a',\qquad b'-u-a',\qquad b-t-m,
$$
where $0\le u\le t$, $|b-b'|\le t-u$, $a'\in\{0,m\}$ and $mp\le rm+sa'$. Suppose the weight of $v_0$ is constant on these strings with respective values $-m,-a',a',m$, and the weight of $v$ is weakly decreasing on each of the first three strings. If the two normalized characters agree then the weights agree on all ambient coordinates, and their heights agree for every grading.

The proof uses `realPairedNormalizedCharacter_eq_iff` to obtain a permutation of the normalized lists. Taking real parts and adjoining identical auxiliary entries preserves multiset equality. `realExteriorTranslationWeightBounds` gives zero total weight, individual bounds and the bound on total negative weight. After reindexing, `realSegmentTranslationWeights` forces all four corrections. Restriction back to the original coordinates and evaluation on the grading give the two conclusions. Padding allows a missing unshifted inner string to be supplied on both sides when the other hypotheses hold.
