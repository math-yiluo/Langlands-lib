# Contour segments with explicit pole factors

`DatumGramContour.HasPoleSegments G x y I` requires a regular segment from $x(T)$ to $y$ for each $T\ge 1$. On the plane through $x(T)$ the coefficients must satisfy
\[
 \|G_i(z)\| \le A (1+\|z\|)^N
 \left|\prod_{p\in I}(z_{p_1}-z_{p_2}-1)\right|^{-1}
\]
with $A,N$ independent of $T,i,z$. This refines the scaling estimate used in `HasDominantBounds.scaled_segments` by retaining the imaginary differences inside the denominator.

`HasDominantBounds.pole_segments` constructs such coefficients when the near real slots are $(1+1/T)r$, the far real slots and $r$ are both decreasing in the weak sense, and the far gaps on all dominant pairs are at least two. Choose any subset $J$ of the dominant pairs such that the remaining pairs $I$ have gaps at least one in $r$. On the far plane the new coefficients are the old ones multiplied by `wallMultiplier J t`.

The proof takes the holomorphic numerator from `HasDominantBounds`, multiplies it by the entire quotient from `wallMultiplier_factor`, and divides by the product indexed by $I$. Every real gap for $I$ is at least $1+1/T$ throughout each segment by convexity. This gives a nonzero denominator and the segment growth bound for each fixed $T$. All the segments lie in one strip of bounded real parts, so keeping the denominator intact gives the displayed estimate with uniform numerator bounds. On the far plane the factorization of the full product gives the claimed identity.
