# Vanishing outside the middle degree on the Harris CM tower

`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.cmHarrisKottwitzRegularVanishing` proves
`CMHarrisKottwitzRegularVanishingStatement`
([statement](HarrisTaylorCMKottwitzRegularStatement.md)) for the Library's CM Shimura
varieties with Harris's signature. The charts have signature `(n - 1, 1)` at the
distinguished real place and `(n, 0)` at the others. Assume the hypotheses of the published
statement and that the algebraic representation `ρ` of the similitude group on `W` has
regular highest weight (`AlgebraInvolution.IsRegularHighestWeight n ρ`). Then for every
coefficient place `λ` and every degree `i ≠ n - 1`, the fixed-vector comparison in degree
`i` implies that the Hecke multiplicity space `W^i(π_f)_λ` is zero (`Subsingleton`).

This is the vanishing in Kottwitz, *On the λ-adic representations associated to some
simple Shimura varieties*, Invent. Math. 108 (1992), printed p. 658, where the cohomology
vanishes outside the degree `dim S_K`. Harris's signature is the case with a single
noncompact factor `U(n - 1, 1)`, and there `dim S_K = n - 1`.

The theorem takes the variables of the statement module, in the same order. These are
the division algebra data `D`, Harris's charts `C`, the geometric inputs of the tower
(`preservation` through `htor`), the representability `q`, the coefficient representation
`ρ`, the inputs `existence`, `geometry` and `hRigid`, and the level `U`. Its universe
parameters are `wS` and `wR`.

## Proof

The Lean proof applies `cmHarrisKottwitzRegularVanishing_of_matsushima`
([Matsushima reduction](HarrisTaylorCMKottwitzMatsushimaStatement.md)) to two theorems of
the Library.

- `Langlands.Archimedean.specialUnitaryRegularVanishing`
  ([proof](../../Representation/Archimedean/SpecialUnitaryRegularVanishingProof.md))
  proves `Langlands.Archimedean.SpecialUnitaryRegularVanishingStatement`. Write
  `K = S(U(p) × U(n - p))` with complexified Lie algebra `𝔨`. Let `V` be an irreducible,
  admissible, unitarizable `(𝔰𝔩_n(ℂ), K)`-module and `F` an irreducible
  finite-dimensional representation of `𝔰𝔩_n(ℂ)` of regular highest weight. Then
  `H^i(𝔰𝔩_n(ℂ), 𝔨; V ⊗ F)` is zero for `i ≠ p (n - p)`. This is Vogan and Zuckerman,
  *Unitary representations with non-zero cohomology*, Compositio Math. 53 (1984),
  Theorems 5.5 and 5.6.
- `cmHarrisLambdaCohomologyMatsushima`
  ([proof](HarrisTaylorCMLambdaCohomologyMatsushimaProof.md)) proves
  `CMHarrisLambdaCohomologyMatsushimaStatement`. Suppose `H^i(S_U ×_F F̄, W)_λ` is
  nonzero. Then there are an irreducible, admissible, unitarizable
  `(𝔰𝔩_n(ℂ), S(U(n - 1) × U(1)))`-module `X` and an irreducible finite-dimensional
  representation `σ` of `𝔰𝔩_n(ℂ)` of regular highest weight on a space `F` such that
  `H^i(𝔰𝔩_n(ℂ), 𝔨; X ⊗ F)` is nonzero. The argument combines complex uniformization, the comparison of
  `λ`-adic cohomology with the cohomology of the complex points, Matsushima's formula
  (Kottwitz 1992, printed p. 655, citing Borel and Wallach, *Continuous cohomology,
  discrete subgroups, and representations of reductive groups*, VII.5.2), and the
  reduction from the similitude group to `SU(n - 1, 1)`.

The reduction uses the Vogan–Zuckerman statement with `p = n - 1`, where
`p (n - p) = n - 1` (`pred_mul_sub_pred`). The two inputs together give
`H^i(S_U ×_F F̄, W)_λ = 0` for `i ≠ n - 1`
(`cmHarrisLambdaCohomologyRegularVanishing_of_matsushima`). The isomorphism
`cmHarrisLambdaTowerExtendScalarsFixedVectorsIso` identifies the vectors fixed by the
level of `U` in the cohomology of the tower with this group. The Hecke multiplicity space
in degree `i` consists of `H(U)`-linear maps into those fixed vectors, so it is zero
(`cmHarrisKottwitzRegularVanishing_of_lambdaCohomologyVanishing`).

The vanishing statement does not involve a Kottwitz polynomial. It is therefore also the
vanishing input of
`RightFrame.cmHarrisKottwitzRegularMiddleDegree_of_traceIdentity`
([right-frame statements](RightFrame/HarrisTaylorCMKottwitzRegularStatement.md)).
