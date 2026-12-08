# The Jacquet integral on the exceptional principal series over \(\mathbb C\)

This module proves the last assertion of `KPComplexExceptionalWhittakerStatement`
(Kazhdan–Patterson, *Metaplectic forms*, Theorem I.6.5(c), complex case). Let
\(\chi_0,\dots,\chi_m\) be continuous characters of \(\mathbb C^\times\) with
`IsKPComplexExceptional m n` and \(0<n\), let \(V\) = `principalSeries ℂ (m + 1) χ`, let \(\mu\) be
a Haar measure on the upper unipotent group \(N\) (Borel structure) and \(\psi\) a nontrivial
unitary character of \(\mathbb C\). Then (`jacquetWhittaker`) the Jacquet integrand
\(u\mapsto\overline{\psi}(\sum_i u_{i,i+1})f(w_0^{-1}u)\) is integrable for every \(f\in V\), and
there is a linear functional `jac` on \(V\) with `jac f = kpComplexJacquetIntegral ψ μ f` which is
a continuous Whittaker functional (`IsKPComplexContinuousWhittaker`), is not zero, and of which
every continuous Whittaker functional on \(V\) is a multiple.

## The Jacquet integral as an open-cell integral

Write \(\psi=\psi_a\) for the scaled standard character (`exists_complexScaledCharacter`).

- `standardCharacter_eq_complexWhittakerCharacter`,
  `conj_standardCharacter_eq_complexWhittakerCharacter`: the standard character of \(\psi\) on
  \(N\) is `complexWhittakerCharacter a`, and its conjugate is `complexWhittakerCharacter (-a)`
  (`complexScaledCharacter_neg`).
- `jacquetPhase ψ` is the phase \(u\mapsto\overline{\psi}(\sum_i u_{i,i+1})\), and
  `jacquetIntegral_smul_entryHaar` writes the Jacquet integral for
  \(c\,\)`entryHaar ν (m + 1)` as \(c\) times the phase-twisted open-cell integral
  `phaseIntegral (jacquetPhase ψ) ν f 1` (using \(w_0^{-1}=\) `weylLong`).
- `phaseIntegral_jacquetPhase`: that phase-twisted integral is the Library's
  `openCellIntegral (-a) (entryHaar ν (m + 1)) f`.
- `openCellIntegral_rightTranslation`: right translation of \(f\) by \(u\in N\) multiplies the
  open-cell integral at the identity by `complexWhittakerCharacter (-a) u`
  (`openCellIntegral_left_mul`, right invariance of the entry-product Haar measure).
- `exists_openCellIntegral_ne_zero`: if the exponents of character data `ds` of length \(m+1\) are
  strictly dominant, some vector of `complexStandardModule (m + 1) ds` has nonzero open-cell
  integral at the identity. Writing `ds = characterList l p` (`exists_characterList`), strict
  dominance places \(p\) in the chamber where the analytically continued Jacquet integral is the
  open-cell integral (`continuedJacquet_chamber`), and the continued Jacquet integral is nonzero on
  a \(U(m+1)\)-finite vector (`complexJacquetNonzero`).

## Multiplicity one

- `toSmoothStandard hχ` identifies \(V\) with the smooth standard module
  `SmoothStandard (m + 1) (exceptionalData m χ hχ)` (`principalSeries_eq_exceptionalData`).
- `isFiniteOrder_of_continuousWhittaker`: a continuous Whittaker functional on \(V\), transported to
  the smooth standard module, is a finite-order Whittaker functional for the character
  `complexWhittakerCharacter a` (`IsFiniteOrderWhittakerFunctional`). The covariance is the
  same identity. For the bound, the functional is bounded by \(C_0B\) whenever all derivatives
  along the words of a finite set \(S_0\) are bounded by \(B\) on \(U(m+1)\). By
  `CompactWords.exists_compactWordBound_finset` such derivatives are bounded by \(C_1B\) whenever
  the derivatives along a finite set \(S\) of skew-Hermitian words are bounded by \(B\). Given a
  compact difference bound of order \(J=\max_{D\in S}|D|\) with constant \(R\), these are bounded
  by \(R\prod_{X\in D}\|X\|\le RM\) with \(M=\sum_{D\in S}\prod_{X\in D}\|X\|\)
  (`norm_iteratedRightDerivative_le_of_differenceBound`), and \(R\ge0\) (the difference bound with
  no differences). Hence the functional is bounded by \(\max(C_0,0)\,C_1MR\).
- `eq_smul_of_continuousWhittaker`: every continuous Whittaker functional on \(V\) is a multiple
  of any nonzero one, by the Library's `complexSmoothWhittakerMultiplicityOne`.

## The Jacquet functional

- `jacquetLinear ψ μ V hV` is the Jacquet integral as a linear functional on a submodule \(V\) of
  functions on which the integrand is integrable.
- `jacquetWhittaker`: integrability is `integrable_jacquet`. Write
  \(\mu=c\,\)`entryHaar lebesgueHaar (m + 1)` with \(c>0\) (`exists_eq_smul_entryHaar`). The
  Whittaker covariance follows from `openCellIntegral_rightTranslation`. The bound uses the single
  word \([\,]\): by `exists_norm_phaseIntegral_le` (with the strictly dominant exponents
  `isStrictlyDominant_exponent`), if \(|f|\le B\) on \(U(m+1)\) then \(\|\)`jac f`\(\|\le cC_0B\). Nonvanishing is
  `exists_openCellIntegral_ne_zero` for the character \(-a\). Multiplicity one is
  `eq_smul_of_continuousWhittaker`.
