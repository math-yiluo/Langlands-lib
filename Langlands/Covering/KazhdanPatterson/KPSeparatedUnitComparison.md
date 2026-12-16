# Normalized unit comparison at a separated power

Work over a nonarchimedean local field $F$ of characteristic zero. Let $x$ be a tuple of primary blocks in a Levi subgroup $M$ of $G=\mathrm{GL}_{r+1}(F)$, writing $X$ for its image in $G$. Assume the centralizer of the semisimple part of $X^n$ lies in $M$. For the comparison take $n$ odd and prime to the residue characteristic, a primitive $n$-th root in $F$, `KPMezoAssumptionOne n (r+1) c`, and split data for the twisted cocycle with base the integral subgroup $K$.

`reducedWeightedUnit` evaluates the linear unit at $y^{-1}gy$ and multiplies by the Levi weight at $y$ and the reduced Weyl factor at $g$. `reducedWeightedCoveredUnit` evaluates the covered unit on the twisted star of $y^{-1}gy$ and uses the factor at $g^n$. The weight satisfies `IsLeviWeight`, including vanishing on conjugators preserving a nontrivial partition of the blocks.

`Separated.units_out` shows that the linear expressions at all block translates of $x$ by $n$-th roots of unity and the covered expression at $x$ are well defined on $G_{X^n}\backslash G$. This uses the common centralizer and left Levi invariance. Take a measure on this quotient for which the unweighted integral of $1_K$ at $X^n$ converges absolutely. Then `Separated.unit_comparison` proves absolute convergence of all these weighted integrals and equates the sum of the linear integrals, with one block scalar fixed to one, to the covering integral.

Indeed the integral subgroup is closed under powers, so on each translated orbit the weighted unit before normalization is bounded in norm by the weighted unit at the power. The bound on separated weights gives integrability of this majorant. The identity follows from `tame_integral_transfer` with `isTameNormalization_reduced`.

If $X^n$ is semisimple, closed embedding of the orbit gives compact support on the quotient and continuity follows from openness of $K$. Consequently `Separated.semisimple_unit_comparison` gives the result for every measure finite on compact sets, even for repeated eigenvalues. These are internal deductions from the tame unit transfer and the orbit bounds.
