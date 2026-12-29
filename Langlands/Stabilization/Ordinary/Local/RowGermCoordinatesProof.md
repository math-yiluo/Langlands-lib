# Interpolation, recovery and change of coordinates

`rowGermCoordinates` assumes that $g(r_i)$ eventually agrees with $r_i$ on each fixed test class and that, for every subspace $N$, eventual membership of $g(r_i)$ in $N$ is equivalent to $L\subseteq N$. Taking $N=L$ gives eventual membership in $L$ itself.

For a finite basis of $L$, the inclusion $L\hookrightarrow (A.Q)^*$ is injective, so the evaluation map $A.Q\to L^*$ is surjective by `LinearMap.flip_surjective_iff₁`. Compose with the quotient from actual tests and evaluate on the basis. The resulting linear map onto tuples has a linear right inverse.

Expand $g(r_i)$ in the basis whenever it lies in $L$. Applying evaluation at $f$ gives the expansion of $r_i(f)$ eventually, by the evaluation hypothesis. In particular this works for the interpolating test. Conversely, if a class and an interpolant have the same expansion, apply the subspace criterion to the kernel of evaluation on their difference. The whole subspace $L$ annihilates this difference, giving recovery. Apply recovery to an interpolant for the first of two tuples to obtain independence.

Finally, given $L\subseteq U$ and a basis of $U$, apply each of its coordinate maps to the image of the expansion under $L\hookrightarrow U$. The calculation holds simultaneously for every larger coordinate at each index where $g(r_i)$ lies in $L$. The larger basis need not be finite.
