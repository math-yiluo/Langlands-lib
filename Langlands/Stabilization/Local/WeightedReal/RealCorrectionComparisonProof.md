# Comparing the correction products after two restrictions

`realCorrectionComparison` proves `RealCorrectionComparisonStatement`.
The proof implements the passage from geometric to real coefficients
and the comparison in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.3–5, pp. 189–196.

For the finite recursion on geometric roots, let \(N(\beta)\) count the
strictly higher integral multiples of \(\beta\) among the roots. Every
such multiple has a strictly smaller count. Indeed, its own higher
multiples are among those of \(\beta\), and it cannot be one of its own
higher multiples since its norm is positive. Induction on the recursion
depth \(k\) now shows that depths \(k+1\) and \(k\) give the same answer
at \(\beta\) whenever \(k>N(\beta)\). This holds at the depth given by
the number of roots. Expanding one more step and adding back the sum
over higher multiples recovers the leading coefficient.

The finite sum argument `projected_ray_sum` works for a linear map \(f\)
which sends every source root to a target root or zero. Fix an indivisible
target root \(\alpha\). If \(f(\beta)\) is a positive multiple of
\(\alpha\), so is the image of every positive multiple of \(\beta\)
in the source. Conversely, if \(f(n\beta)\) is in this block, then
\(f(\beta)\) is nonzero. The unique target block containing \(f(\beta)\)
also contains \(f(n\beta)\), so its indivisible root is \(\alpha\).
Thus the inverse image of a target block is a disjoint union of source
blocks. Summing first over fibers and then regrouping by these blocks
commutes with applying \(f\) to the coefficient vectors.

Apply this argument first to projection onto the real split center,
using finite inversion. The resulting sum on each block is precisely
Arthur's vector there. Apply it again to projection onto the twisted
split component followed by the inverse coordinate isometry. Subtracting
gives zero on each twisted block. The identity of products follows
by adding the exponents root by root. Finally `rootComparison` gives
the smooth residual family, agreement on regular heights, nontriviality
of the approach filter, and convergence of the face sums at each fixed
spectral parameter.
