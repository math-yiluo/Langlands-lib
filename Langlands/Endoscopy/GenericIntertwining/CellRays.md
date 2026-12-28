# Rank-one tests on opposite rays

This is a choice of accumulating parameters for the nonarchimedean
reduction of AGIKMS v3, Theorem 1.8.1, §§2.1–2.3. It uses the Weyl
integral of §1.7, pp. 24–25, the continued scalar functionals of §1.8,
p. 27, and the rank-one comparisons in revised §2.6 and §2.7.

For a nonzero complex slope \(c\), `ShahidiStep.ray` takes \(z=t/c\)
as \(t\) tends to zero through positive real values. This gives a
filter finer than the punctured neighborhood of zero. For multiplicity
\(n>0\), the bound \(t<1/(2n)\) puts \(ncz\) in the common strip of
`DiagonalFiber`. `strips` imposes these bounds simultaneously for any
finite list, including repeats.

`InversionField.DiagonalStep` fixes a common Jacquet line with height
data and either of the two measured diagonal models. Its `fibers`
theorem uses openness of the Jacquet continuation domain at zero and
the strip bound. For `coefficient`, assume the Weyl representative is
in the compact subgroup and the intertwining map realizes the weak
integral at the identity for all sections frequently on that ray.
Right translation gives the integral at every point. Applying the cell
coefficient with `IsSystem` gives the unnormalized comparison on an
accumulating set.

`WallWord.DualWord.testsOfRays` treats a pair of words with the
prescribed field lists, graded factors and duality of opposite weights.
It uses the ray for \(c\) in the shifted calculation and that for
\(-c\) in the return calculation. Each direction requires the measured
`CellReduction` frequently on its own ray subject to the strip bounds.
The proof supplies those bounds, evaluates the reductions using the
assembly's `IsSystem`, and applies `DualWord.tests` on a common
connected neighborhood of zero. This gives `GammaTests` under the
stated analyticity, nonvanishing and generic representation hypotheses.
The two integral calculations need no common point of convergence.

The root calculations use (S1′), with the opposite character on
both the inverse lambda constant and the gamma factors. Formula (S2′)
keeps the original character on the inverse lambda constant. The
strip argument only controls the parameters. The measured
factorizations and the realization of the integrals remain separate
hypotheses.
