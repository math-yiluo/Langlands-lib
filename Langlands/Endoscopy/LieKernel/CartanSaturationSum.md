# Summing saturation volumes on an annulus

Let $d=\dim L$, $t=\dim T$, and $0<|a|<1$. For regular $B\subseteq T$ at level $\delta$, `SummedBound` asks for a uniform finite constant $C$ in
$$
\sum_{n\ge0}|a|^{nJ}\mu\bigl(K\cap\operatorname{sat}(a^{-2n}B)\bigr)
\le C\delta\nu(B).
$$
In `summedBound_of_annulus`, $K$ is compact and admits the ordinary local estimate at every point. Each point in $K$ with nilpotent adjoint has adjoint rank strictly greater than $r$, where $r\le d-t$. The desired exponent $J=2d-r$ comes from the determinant of the slice dilation. By monotonicity and subadditivity, the summed estimate passes to subsets and finite unions. Compactness therefore reduces the calculation to a neighbourhood of each point of $K$.

The parameter scaling formulas replace $\delta\nu(B)$ by $|a|^{-n(d+t)}\delta\nu(B)$ in the ordinary estimate. If $r<d-t$, the Jacobian leaves the factor $|a|^{n(d-t-r)}$, whose geometric series has finite sum. This proves `summedBound_of_subcritical`.

When $r=d-t$, the factors cancel exactly. Near any point with nilpotent adjoint, the strict rank increase excludes every scaled regular saturation. At any other point choose a nonzero characteristic coefficient in degree $i<d$ of the adjoint. Its absolute value is locally constant there by continuity of the coefficient and the nonarchimedean absolute value. Shrink the neighbourhood so that this value is a fixed $c>0$.

In `summedBound_of_level`, invariance under Lie automorphisms and homogeneity of degree $d-i$ allow the $n$th summand to use only the open subset
$$
B_n=\{y\in B: |[X^i]\operatorname{charpoly}(\operatorname{ad}y)|=c|a|^{2n(d-i)}\}.
$$
The levels strictly decrease, so the $B_n$ are pairwise disjoint. Each retains the same regularity level $\delta$. After cancellation the ordinary bound now gives $C\delta\nu(B_n)$, and countable additivity gives $\sum_n\nu(B_n)\le\nu(B)$. Only these open parameter sets require measurability for this sum.
