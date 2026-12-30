# Cocharacter indices for a full Frobenius cycle

For a commutative group $J$ with return automorphism $\sigma$ let $F$ be the rotation on $J^{n+1}$ with $\sigma$ on the last edge. The isomorphism `cycleComparison` is

$$
 J^{n+1}/(1-F)J^{n+1}\longrightarrow J/(1-\sigma)J,
 \qquad [a]\longmapsto\prod_{i=0}^n [a_i].
$$

The product is invariant under the shift since $[\sigma(x)]=[x]$. Thus the map kills every boundary. Putting an element in position zero and identities elsewhere gives surjectivity.

For the converse kernel inclusion use the successive products $p_0=1$, $p_{i+1}=a_{i+1}p_i$ of `CyclicLang`. The identity `first_factor` decomposes $a$ as the boundary of $p$ times the tuple supported at position zero with entry $a_0\sigma(p_n)$. If the product class is trivial, the latter entry is $b/\sigma(b)$ for some $b$. Hence $x_i=p_i b$ solves $a F(x)=x$, by `solve_rotate`. This proves the kernel equality, and the first isomorphism theorem gives the displayed comparison.

In `IndexedOrbits.cycle` we compose this isomorphism with the given comparison for the return map. The cyclic representative from `CyclicOrbitList` has twist supported at position zero, so its ordinary index is the original one with the same sign convention. For arbitrary tuples `cycle_compare` gives the product of the coordinate comparisons. Finally `cycle_lang` transfers solvability of the integral centralizer Lang equation to the cycle by the same recursion. Stability of the preimage of the integral subgroup follows from equivariance of the centralizer embedding.
