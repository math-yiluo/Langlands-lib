# Proof of rapid decay of smooth cuspidal convolutions

`groupSchemeFullAEL2CuspidalConvolutionRapidDecay` proves
`GroupSchemeFullAEL2CuspidalConvolutionRapidDecayStatement`.

## The common set of representatives

The proof first applies `adelicNormOneCuspidalRapidDecay` to the smooth
relative dimension `hG.smoothDimension_spec` and the closed embedding
\(\rho\). This gives a set \(\Omega\subset G(\mathbb A_F)^1\) such that every
norm-one point has a rational left translate in \(\Omega\). On \(\Omega\),
every adelically smooth function that is left invariant under the rational
points, has vanishing proper represented constant terms, and has all its
archimedean orbit derivatives bounded by \(C\,H_\rho^R\) for one exponent
\(R\) decays faster than every inverse power of \(H_\rho\). The set
\(\Omega\) is chosen before any test function, cuspidal input, derivative
word or exponent, so it serves every one of them.

`positiveQuotientLpSmoothing_globalGrowth` gives one exponent \(R\) for all
test functions. For each test function \(h\) and each derivative word
\(s\) it bounds \(|D_s(h*\phi)(x)|\) by \(C\,H_\rho(x)^R\,\|\phi\|\). The
constant \(C\) depends on \(h\) and \(s\) only.

## Smoothness and the quotient representative

For a test function \(f\) and an input \(\phi\) of the closed cuspidal
subspace, `groupSchemeQuotientL2SmoothRepresentative` (the published proof
of `GroupSchemeQuotientL2SmoothRepresentativeStatement`), applied to the
underlying \(L^2\) class of \(\phi\), gives four things:

- adelic smoothness of \(\psi=f*\phi\);
- a continuous quotient function \(v\) whose pullback is \(\psi\);
- the almost-everywhere equality of \(v\) with the integrated action of
  \(f\) on \(L^2(Q)\);
- for each derivative word \(s\), the test function
  \(k_s=\) `s.foldr (rightConvolutionKernelDerivative hsmooth) f` with
  \(D_s\psi=k_s*\phi\).

By `fullAEL2CuspidalIntegratedAction_val`, the underlying class of the
integrated cuspidal action `fullAEL2CuspidalIntegratedAction` is that
integrated \(L^2(Q)\) action. This gives the smoothness, pullback and
almost-everywhere clauses of the statement.

## Decay of one smoothed cuspidal vector

The auxiliary claim `hCuspDecay` concerns an integrable test function
\(h\) and the smoothing \(h*\phi\). It says that
\(|h*\phi|\,H_\rho^m\) is bounded on \(\Omega\) for every \(m\). The proof
takes the quotient representative \(v\) of \(h*\phi\) given above. The
integrated cuspidal output of \(h\) lies in the cuspidal subspace and its
class is almost everywhere \(v\). So
`groupSchemeFullAEL2ContinuousCuspidality` gives the vanishing of the
normalized constant terms of \(v\). The radical-image comparison
`hasZeroProperParabolicConstantTerms_of_normalized` turns these into the
proper represented constant terms of the pullback \(h*\phi\). Left
invariance under the rational points follows from
`positiveQuotientLpSmoothing_invariant` and
`rationalSubgroup_le_positiveRationalSubgroup`. The growth bound of
`positiveQuotientLpSmoothing_globalGrowth`, with constant
\(C\,\|\phi\|\), supplies the last hypothesis of the decay statement on
\(\Omega\).

## Derivatives

For a word \(s\), the kernel \(k_s\) is an adelic test function. It is
continuous with compact support, hence integrable for the Haar measure.
Rewriting \(D_s\psi\) as \(k_s*\phi\) and applying `hCuspDecay` to \(k_s\)
gives the bound for \(D_s\psi\) on the same set \(\Omega\). The empty word
is the bound for \(\psi\) itself.

## Sources

The empty derivative word gives the smoothed-vector conclusion of
Getz–Hahn, *An Introduction to Automorphic Representations* (2024),
Theorem 9.6.4, printed p. 264 (PDF p. 276), for the Library's full-group
test functions and its norm-one reduced-set formulation. Getz–Hahn define
rapid decrease by estimates on Siegel sets, Definition 9.6.1, printed
p. 263 (PDF p. 275). Here the bound is stated with the matrix height on
the one reduced set \(\Omega\). Getz–Hahn deduce Theorem 9.6.4 from their
Proposition 9.4.7. The Lean proof instead combines the polynomial growth
of smoothed quotient vectors with the norm-one decay theorem
`adelicNormOneCuspidalRapidDecay`. Each derivative is identified with
convolution by a differentiated kernel. This follows the smoothing
argument of Mœglin–Waldspurger, *Spectral decomposition and Eisenstein
series* (1995), I.2.5(b), printed p. 27 (PDF p. 10 in
`05.2_pp_18_40_Automorphic_forms_growth_constant_terms.pdf`).
