# Holomorphy of the Jacquet integrals of word derivatives of a flat family

Part of the proof of `KPComplexJacquetContinuationSeminormBoundStatement` (module
`KPComplexJacquetContinuationSeminormBound`), on `GL_{n+1}(ℂ)`. The main result,
`differentiableOn_jac_word`, says: for a flat family `F` (`IsKPComplexFlatFamily k F`) and a word
`Xs`, `s ↦ jac (nPic (R(Xs) F_s))`, the Jacquet integral of the word derivative, is holomorphic
on the strict chamber `chamber n` (`Re s_{i+1} < Re s_i`).

## Compact sections

The Library's `ComplexJacquetChamberHolomorphic.compactSection p φ` extends a function `φ` on
`U(n+1)` to `GL_{n+1}(ℂ)` with the radial behaviour of the exponent `p`.

- `compactSection_eq_extension`: it is
  `ComplexPrincipalSeriesExtension.extension (shiftedExponent (n+1) (kpExponent p)) φ`;
  `compactSection_iwasawa`: its value at `diag(a) u κ` is
  `∏_l (|a_l|²)^{p_l + n/2 - l} · φ(phase(a) κ)`.
- `compactSection_add`, `compactSection_smul`, `compactSection_zero`: it is linear in `φ`.
- `profile h` is the restriction of `h` to `U(n+1)`. `compactSection_profile`: a function `h` in the
  principal series of `kpComplexCharacterFamily k s` is `compactSection s (profile h)`, by the
  Iwasawa decomposition and Library `ComplexGramFormula.principalSeriesCharacter_eq`.
- `continuous_compactSection` (Library `contDiffOn_gramExpression`, `continuous_phaseOrthPart`).
- `norm_compactSection_le`: `|compactSection p φ x| ≤ C · |sphericalMajorant (n+1) (Re p) x|` if
  `|φ| ≤ C`, since the radial factor only depends on `Re p`.
- `integrable_nPic_compactSection`: for `p` in the chamber and continuous `φ`, the compact section
  is integrable on the open cell (`isStrictlyDominant_re_kpExponent`,
  `integrable_nPic_sphericalMajorant`).

## Holomorphy

- `differentiableOn_jac_compactSection`: for continuous `φ`, `p ↦ jac (nPic (compactSection p φ))`
  is holomorphic on the chamber. This is the Library's
  `ComplexJacquetChamberHolomorphic.complexJacquetChamberHolomorphic`, with
  `kpComplexCoordinateJacquetIntegral_eq_jac` and the comparison
  `kpComplexCoordinateJacquetIntegral_eq_openCellIntegral` of `KPComplexJacquetOpenCellBridge`.
- `jac_smul` and `differentiableOn_jac_compactSection_sum`: the same for profiles
  `∑_e c_e(p) φ_e` with entire `c_e` and continuous `φ_e`, by linearity of `jac` on the integrable
  compact sections.
- `differentiableOn_jac_word`: by `isExp_iteratedRightDerivative`, on `U(n+1)`
  `R(Xs) F_s = ∑_e c_e(s) a_e · R(D_e) F_s` with skew-Hermitian words `D_e`. By flatness and
  `iteratedRightDerivative_eqOn_unitary`, `R(D_e) F_s = R(D_e) F_0` on `U(n+1)`. Hence
  `R(Xs) F_s = compactSection s (∑_e c_e(s) φ_e)` with the continuous profiles
  `φ_e = a_e · R(D_e) F_0` independent of `s` (`compactSection_profile`), and the previous item
  applies. `continuous_toUnits` is the continuity of the inclusion of `U(n+1)`.
