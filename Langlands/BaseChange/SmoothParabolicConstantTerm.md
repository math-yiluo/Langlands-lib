# Smoothness and positivity of archimedean parabolic constant terms

Let \(F\) be \(\mathbb R\) or \(\mathbb C\) (any `RCLike` field), \(G=GL_n(F)\),
\(P=MU\) a standard upper block parabolic with Levi \(M=\prod_i GL_{n_i}(F)\),
\(K\) a compact subgroup of \(G\) and \(\mu\) a measure on \(U\times K\) that is
finite on compact sets. For a continuous weight \(w\) on \(M\) and a continuous
compactly supported \(f\) on \(G\), `continuousParabolicConstantTerm` is
\[
(T_w f)(m)=w(m)\int_{U\times K} f(k^{-1}\,m\,u\,k)\,d\mu(u,k).
\]
This is the descended test of the ordinary parabolic descent used for split
archimedean matching in Henniart and Herb, *Automorphic Induction for GL(n)
(over Local Nonarchimedean Fields)*, §7.7. The module proves the regularity
and positivity that the trace formula needs from it.

Smoothness on \(M\) is stated through `leviExtension`, the extension by zero of
a function on \(M\) to tuples of block matrices (`LeviBlocks`). The condition
is `ContDiffOn ℝ ∞` on the open set `leviUnitTuples` of tuples of invertible
blocks. Smoothness on \(G\) is `ContMDiff` for the matrix model
`Archimedean.matrixModel`, the Library's real Lie group structure on
\(GL_n(F)\).

`SmoothParabolicConstantTermStatement` has three parts.

1. If \(w\) is smooth on the invertible block tuples and \(f\) is smooth, then
   \(T_w f\) is smooth on the invertible block tuples.
2. If \(w\) and \(f\) take nonnegative real values, so does \(T_w f\).
3. If \(\mu\) charges nonempty open sets, \(f\) takes nonnegative real values,
   \(w(m)\) is a positive real number and \(f(m)\) has positive real part at
   \(m\in M\) (embedded block-diagonally), then \((T_w f)(m)\) has positive real
   part.

`smoothParabolicConstantTerm` proves it.

## Proof

All three parts use `radicalSupport`, a compact subset of \(U\times K\) that
contains the support of \((u,k)\mapsto f(k^{-1}muk)\) for every \(m\). It is
the radical projection of the preimage, under the closed embedding
\(M\times U\to G\), of the compact set of \(K\)-conjugates of the support of
\(f\), times \(K\).

For smoothness, `blockDiagonalCLM` is the real-linear block-diagonal map from
block tuples to \(n\times n\) matrices. For \((u,k)\) the map
\(X\mapsto k^{-1}\,\mathrm{diag}(X)\,u\,k\) is continuous real-linear and
depends continuously on \((u,k)\). It sends invertible tuples to invertible
matrices. The extension by zero of \(f\) to matrices is smooth on the
invertible matrices (`Archimedean.contDiffOn_unitsExtension`). So
`compactLinearParameterIntegral` gives smoothness of the integral over
`radicalSupport`. This integral equals the integral over \(U\times K\) on
invertible tuples. Multiplying by the smooth extension of \(w\) gives part 1.

For parts 2 and 3 the integrand is continuous with compact support. Its real
part integrates to the real part of the integral, and its imaginary part
vanishes. Nonnegativity of the integral gives part 2. In part 3 the integrand
at \((1,1)\) is \(f(m)\). Then
`Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero` gives a positive
integral.

`contDiffOn_leviExtension_halfModulus` also proves that the archimedean half
modulus `archimedeanLeviHalfModulus` is smooth on the invertible block tuples.
This is the weight of the archimedean descent. By `det_lowerAdjoint` its
square is \(|N_{F/\mathbb R}(\prod_{i>k}\det m_i^{\,n_k}\det(m_k^{-1})^{n_i})|^{-1}\).
The determinant is polynomial in the entries. The ring inverse is smooth on
invertible matrices, and the norm to \(\mathbb R\) is the determinant of left
multiplication (`Langlands.Analysis.contDiff_continuousLinearMap_det`). The
absolute value, the inverse and the square root are smooth away from zero.
