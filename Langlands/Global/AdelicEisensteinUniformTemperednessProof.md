# Uniform temperedness of Eisenstein series on compact sets of unitary parameters

`Langlands.Global.eisensteinUniformTemperedness` proves
`Langlands.Global.EisensteinUniformTemperednessStatement` in the module
`Langlands.Global.AdelicEisensteinUniformTemperednessProof`. For the supplied continuation `E`
of the Eisenstein series of a square-integrable inducing form, the theorem bounds the values
at `i e(x)` for `x` in a compact set `C`. A single exponent of `adelicLogHeight` works for every
algebraic Siegel setup, every weak-chamber threshold and every compact right factor. The
multiplicative constant may depend on those choices, and the bound carries the square root of
`siegelModulus`. [Statement](AdelicEisensteinUniformTemperednessStatement.md)

## Source

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107,
§4.2, published p. 17, Proposition 4.1 and (4.5). The statement formalizes the estimate for the
identity differential operator in (4.5), expressed using the Siegel modulus and logarithmic
matrix height. Delorme applies Mœglin–Waldspurger's Lemma I.4.1 uniformly to the family on a
compact subset of imaginary parameters.

The registered source is `delorme-2023-spectral-theorem-langlands` with folder SHA-256
`e8b15973ea4ddbc7c7ba7f8fdf4eac5b42db2de9f74209baad19948cbfeb517b`. The locator refers to
`Delorme--On the spectral theorem of Langlands--2023.pdf`, SHA-256
`9b2e82af72ac45c9745357d475153d43d29ec3e1ea68bf51980acf466110e2df`.

## Proof

The Lean theorem applies `eisensteinUniformTemperedness_of_criterion` to three proved results.

1. `uniformTemperednessCriterion_of_halfModulusRootProduct halfModulusRootProduct` supplies
   the uniform criterion. The half-modulus identity expresses the square of the half modulus
   through the positive relative roots with their multiplicities. The criterion uses the
   constant-term shift equations and decay of successive constant-term differences in an
   induction on simple roots. It compares torus coordinates with `adelicLogHeight` in the
   family attached to each Siegel setup. It gives logarithmic height exponent `2m` for shift
   order `m` and also covers the matrix size zero.
   [Half-modulus identity](AdelicHalfModulusRootProductProof.md),
   [uniform criterion](AdelicUniformTemperednessCriterionProof.md)
2. `eisensteinUnitaryUniformGrowthReduction eisensteinMeromorphicContinuation` supplies uniform
   moderate growth. The reduction uses Fréchet-valued meromorphic continuation and the scalar
   holomorphy of the supplied `E` on `D` to identify local smooth lifts of `E` on the imaginary
   axis. Compactness of `C` gives a common open finite level, a common growth exponent and a
   bound for each enveloping-algebra derivative over the entire family.
   [Meromorphic continuation](AdelicEisensteinContinuationProof.md),
   [uniform growth reduction](AdelicEisensteinUnitaryGrowthReduction.md)
3. `eisensteinUnitaryExponent` supplies subunitary shift equations for the constant terms of
   `E(i e(x))` for all `x ∈ C`. Their common order works for every standard parabolic in every
   standard family, so it is available before a Siegel setup is chosen.
   [Subunitary exponents](AdelicEisensteinUnitaryExponentProof.md)

The reduction uses the equality of the smooth lift with `E(i e(x))` to transfer the shift
equations to the lift. It applies the criterion to that family and substitutes `E(i e(x))`
back into the resulting pointwise estimate. This gives the bound with the quantifiers of
`EisensteinUniformTemperednessStatement`. [Final reduction](AdelicEisensteinUniformTemperednessReduction.md)
