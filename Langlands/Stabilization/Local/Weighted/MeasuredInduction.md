# Compact recursion at the translated points

Mœglin–Waldspurger, volume 1, II.1.7, pp. 199–200, reduce the general position calculation to descent of weights at equisingular points. `InductionInterval.TestSplitting` separates the noninvariant and compact restriction inputs to that calculation. The compact splitting identity is the one in `WeightedCharacters.ConstantTerms.Splitting`. Its use here concerns orbital distributions evaluated at a fixed translation parameter.

The indices in `InductionInterval` are ordered by inclusion of split components. For $r\le k$ the corresponding Levis satisfy $R\supseteq K$. `Above k` reverses the order on indices $i\le k$ so that the compact recursion uses group inclusion. `idx` forgets this order change and `ambientIndex` selects the ambient group. With $a_i$ the split component at $i$, `relative` is the space $a_k\cap a_i^\perp$. It is the space $\mathcal A_K^i$ used for the volume factor in the compact splitting formula.

For each chart at $i$, take the point translated by the image of the source parameter and use its ambient system at the index corresponding to $r$. `translatedJ` evaluates the noninvariant row on compact tests and `translatedI` evaluates the invariant row on orbital classes. Both maps are zero unless $i\le r$.

For all sufficiently general translations near one, and for each pair $r\le k$ with nonzero correction descent factor, `TestSplitting` asks for a common compact system and constant terms with these properties.

* The constant terms on orbital classes from the ambient group are the prescribed normalized terms. Constant terms commute with the compact maps by the splitting formula with the relative volume factors.
* The translated rows at $k$ and $r$ satisfy the compact recursion in that system.
* The noninvariant row at $r$ is obtained from the one at $k$ by descent on tests. This is the input from descent of weights. Constant terms on actual tests may depend on choices.

The hypothesis contains no descent equation for `translatedI`.
