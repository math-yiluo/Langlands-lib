# Weyl transport of a compact directional phase

For a finite set $S$ of compact Cartan forms, let $d_S(x,Y)$ be the derivative at zero of the symmetric denominator at $x+sY$. The function `compactDirectionalPhase` is $i|d_S(x,Y)|/d_S(x,Y)$, with value zero if the derivative vanishes.

For a positive system and a connected group, `symmetricDenominator_weyl` shows that replacing $x$ by $j^{-1}x$ multiplies the symmetric denominator by the determinant of $j$ on the compact Cartan. Indeed, the root factors are odd and negation pairs the two set differences between the original and transported positive systems. This gives the same parity as the determinant by `det_adjoint_restrict_eq_neg_one_pow`. Differentiating on a line and using that the determinant has norm one and square one gives `compactDirectionalPhase_weyl` for simultaneous transport of $x$ and $Y$. Reversing $Y$ negates the phase by the chain rule.

Apply this to adjacent positive systems differing at $\beta$. Write $N$ for the compact Cayley normal, $H_\beta$ for the compact coroot generator and $A$ for the first positive system. `RealCartanRootTriple.compactWallPhase_mul_jumpSum` rewrites the product of the compact phase at $x$ and the compact jump sum at $y$ as

\[
-\sum_{j\, :\, j^{-1}N=\pm H_\beta}
   \operatorname{compactDirectionalPhase}(A,j^{-1}x,H_\beta)
   \exp(\lambda(j^{-1}y)).
\]

The orientation coefficient from `compactWallJumpSum_eq_oriented` is negative for the positive generator and positive for its negative. Transport absorbs the determinant and reversal of the direction gives the same overall minus sign on both parts of the sum.
