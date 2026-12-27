# Dual torus variations on real rational classes

This calculation specializes the comparison in `KHalfComparison` to regular models with finite geometric outer order, in the setting of Mœglin–Waldspurger I.2.3 and I.4.13. Fix an enclosing maximal torus $T$ for the full centralizer and write $H$ for the group of rational classes from `KClassSubgroup`.

The geometric character group $M$ of $T$ is free of finite rank by `rationalCharacterLattice` after base change. The kernel $N$ of restriction to the full centralizer is also free of finite rank, by embedding it into $M$ and passing to its image as a submodule over the integers. These two facts allow the use of the logarithmic pairing. The quotient $M/N$ need not be free.

An anti-invariant character $x$ of the full centralizer lifts to a character $t$ of $T$. The variation `KFrame.enclosingWeil` uses the dual points given by evaluation of the lifted cycle at $-1$. By `Presentation.weil_character` its character restricted to $H$ is exactly `classSign` at $x$, independently of the lift. Since `classSign` is surjective, `exists_enclosingWeil` realizes every complex character of $H$ in this way for any given enclosing torus.

`KDiagram.OrbitRows.enclosing_shift` applies `CycleChange.shift` to two regular rows compared using this variation. Under the `CycleChange` hypotheses, their factors on the rational classes differ by the sign character of $x$ and a common nonzero scalar. The existence of rows with the required comparison is a separate question.
