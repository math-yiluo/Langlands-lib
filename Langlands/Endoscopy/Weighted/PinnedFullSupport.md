# Strongly regular support in the full derived cover

`FullSupport` separates the geometric alternatives in the strongly regular group reduction of Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.3–5.4 and 6.3. Its constructors give sufficient data for the two cases. Existence of such data at every argument is a separate geometric problem.

## Vanishing

`FullExclusion` requires ramified full matching data if a conjugate in a matching diagram meets the unit. `FullExclusion.zero` uses `FullTwists.Ramified.zero` when such data exist. Otherwise the diagram of each representative shows that its orbit misses the unit. The corresponding orbital integral then belongs to the kernel of the unit evaluation.

For an auxiliary argument, `MissAt` checks the support of one translated coefficient row. Its linear combination belongs to the off-unit span if each supported evaluation does, which proves `missAt_zero`. `FullExclusionAt` allows a separate choice at every translate whose height occurs on the unit. Either the translate misses, or its finite coefficient row agrees with a character multiple of a row satisfying `FullExclusion`.

`full_zero` expands the central average on a resolving family. A nonzero ordinary contribution forces the height condition. The first alternative contradicts nonvanishing, while in the second the inverse character cancels the coefficient multiplier and `FullExclusion.zero` applies. This needs no uniqueness of a translate at the given height. Vanishing at every auxiliary node gives vanishing of the stable terms and hence the endoscopic sum.

## Compact descent

The compact alternative supplies a `FullExpansion`, including the height, center, hyperspecial, vertex and measure data. `FullSupport.identity` uses the two Lie hypotheses `Standard` and `Paired` only on this branch. `Models` asks for the arithmetic and geometric local models only here as well. Under weighted facet independence, \(p>2\), `WaldspurgerGood N p` and the standard and paired Laurent inputs, `specialize` supplies both Lie hypotheses at the main argument and at every induced datum.
