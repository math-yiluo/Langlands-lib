# Laumon's conductor formulas for the ranks of the transform, from their inputs

Module `Langlands.Correspondence.Laumon.FourierLocalRankReduction`.

`FourierLocalRankStatement` (module `FourierRanks`) is Laumon's Proposition (2.3.1.1)
(Laumon 1987, pp. 158–159) in signed form. For `ψ ≠ 1` and a complex `K` on the affine line
whose Weil realization is perverse, it gives seven formulas for the generic and stalk ranks of
`K' = FTψ(K)` and of `K`. This module defines

`FourierLocalRankReduction : Prop`,

the implication from fourteen propositions of the Library to `FourierLocalRankStatement`, all
in the universe `u` of the base field. The theorem

`fourierLocalRank_of_inputs : FourierLocalRankReduction`

proves this implication. The module does not prove the fourteen inputs.

## The inputs

In the order of the implication:

| Input | Module | Content used |
| --- | --- | --- |
| `LocalTermsStatement` | `EulerPoincare` | `a_z(K') ≠ 0` at only finitely many closed points |
| `CurvePerverseLissityStatement` | `FourierRanks` | for perverse `K'`: `a_z(K') = 0 ↔ r_z(K') = r(K')` (Lemme (2.2.1.1)) |
| `FourierStalkEulerCharacteristicStatement` | `FourierRanks` | `r_z(K') = -χ_c(A_{k₁}, K_{k₁} ⊗ Lψ∘Tr(a₁x))`, and `r_0(K') = -χ_c(A_k̄, K)` |
| `ArithmeticFourierInversionStatement` | `FourierRealization` | `FTψ ∘ FTψ ≅ (-1)^*(-)(-1)` |
| `SwanOneTensorStatement` (universes `u, u, u, u+1`) | `SlopeCalculus` | Laumon's Proposition (2.1.2.7) |
| `AffineLineEulerPoincareStatement` | `FourierRankComparisons` | `χ_c(A_k̄, K) = r(K) - Σ deg(x) a_x(K) - s_∞(K)` |
| `InfinityMonodromyRankStatement` | `FourierRankComparisons` | `dim (𝓗ⁿK)_{η_∞}` is the generic rank of `𝓗ⁿK` |
| `FourierKernelTwistStatement` | `FourierRankComparisons` | `r`, `a_x` and the monodromy at `∞` of `K ⊗ Lψ(ax)` |
| `ConstantExtensionEulerCharacteristicStatement` | `FourierRankComparisons` | `χ_c(A_{k₁}, K_{k₁}) = χ_c(A_k̄, K)` |
| `ReflectionTwistRankStatement` | `FourierRankComparisons` | `r` and `r_x` under `(-1)^*(-)(-1)` |
| `FourierBaseChangePointsStatement` | `FourierRankComparisons` | the point under `a₁ ∈ k₁` is closed; reflection; fibres of size `≤ deg x` |
| `PerverseInfinityDegreeStatement` | `InfinityMonodromyProperties` | for perverse `K`, only `n = -1` contributes at `∞` |
| `InfinitySlopeBaseChangeStatement` | `InfinityMonodromyProperties` | slope dimensions at `∞` are the same over `k` and over `k₁` |
| `InfinityKernelLineStatement` | `InfinityMonodromyProperties` | the kernels at `∞` are character lines `χ_a`, additive in `a`, of Swan conductor `1` for `a ≠ 0` |

The proof also uses proved results of the Library. These are the continuity and finite model of
every `infinityMonodromy` (`isLadicContinuous_infinityMonodromy` and
`isLadicDefinedOverFiniteExtension_infinityMonodromy`, module `InfinityMonodromyLadic`), the
comparison of the arithmetic and Weil transforms (`arithmeticFourierWeilComparison`, module
`FourierWeilComparisonProof`), the perversity of the Weil transform for `ψ ≠ 1`
(`isCurvePerverse_fourierTransform_obj_iff`, weil-conjectures), the slope decomposition
(`slopesExact`, module `SlopesProof`), and the modules `SlopeLineTwist` and
`InfinityRankInvariants`.

## Notation

The notation is that of `FourierRanks.md`. `k` is a finite field, `ℓ` a prime different from
its characteristic, `A = fourierLine k`, `ψ ≠ 1` and `K' = FTψ(K)`. `r`, `r_z`, `a_x`, `χ_c`,
`s_∞`, `r_I`, `s_I` and the twisted slope-one Swan conductor `s₁'` are the signed invariants of
`EulerPoincare` and `FourierRanks`. `Σ deg(x) a_x(K)` is the sum over the closed points of `A`
(`conductorSum`). `V = (𝓗⁻¹K)_{η_∞}` is the local monodromy at `∞` and `d_μ = dim V_μ`
(`slopeDim`). For a finite extension `k₁` of `k`, `K_{k₁} = fourierBaseChange k ℓ k₁ K` and
`ψ₁ = ψ ∘ Tr_{k₁/k}` (`traceCharacter`).

## The proof

**Preliminaries.** The affine line is smooth of relative dimension one
(`fourierLine_smoothOfRelativeDimension`), which `LocalTermsStatement` and
`CurvePerverseLissityStatement` require. For `ψ ≠ 1` the transform of a complex with perverse
Weil realization has perverse Weil realization (`isCurvePerverse_arithmeticFourier`). Isomorphic
complexes have the same generic rank and the same stalk ranks (`genericRank_eq_of_iso`,
`stalkRank_congr`). `ψ₁ ≠ 1` because the trace of a finite extension of finite fields is
surjective (`traceCharacter_ne_one_of_ne_one`).

**First formula** (`stalkRank_arithmeticFourier_baseChangePoint_eq_conductors`, for every complex `K`). Let
`z` be the closed point under `a₁ ∈ k₁` and `L = Lψ₁(a₁x)` on `A_{k₁}`.
`FourierStalkEulerCharacteristicStatement` gives `r_z(K') = -χ_c(A_{k₁}, K_{k₁} ⊗ L)`.
`AffineLineEulerPoincareStatement` over `k₁` and `FourierKernelTwistStatement` give

`χ_c(A_{k₁}, K_{k₁} ⊗ L) = r(K_{k₁}) - Σ deg(x₁) a_{x₁}(K_{k₁}) - s_∞(K_{k₁} ⊗ L)`.

The Euler–Poincaré formula for `K_{k₁}` over `k₁` and for `K` over `k`, the equality
`χ_c(A_{k₁}, K_{k₁}) = χ_c(A_k̄, K)` and `s_∞(K_{k₁}) = s_∞(K)`
(`infinitySwan_fourierBaseChange`) give
`r(K_{k₁}) - Σ deg(x₁) a_{x₁}(K_{k₁}) = r(K) - Σ deg(x) a_x(K)`. Hence

`r_z(K') = -r(K) + Σ deg(x) a_x(K) + s_∞(K_{k₁} ⊗ L)`.

At the origin the same computation over `k` gives `r_0(K') = -r(K) + Σ deg(x) a_x(K) + s_∞(K)`
(`stalkRank_arithmeticFourier_origin_eq_conductors`).

**Slopes at `∞`.** From now on `K` has perverse Weil realization, so
`PerverseInfinityDegreeStatement` gives `dim (𝓗ⁿK)_{η_∞} = 0` for `n ≠ -1`. The same holds for
`K_{k₁}` (`finrank_infinityMonodromy_fourierBaseChange_eq_zero`). `V` is continuous with a
finite model (module `InfinityMonodromyLadic`), so it is the direct sum of its finitely many
slope summands, and there are no negative slopes (`slopeDim_of_neg`). By the lemmas of
`InfinityRankInvariants`:

- `r(K) = -(Σ_{μ<1} d_μ + d_1 + Σ_{μ>1} d_μ)` (`genericRank_eq_neg_slopeDim`);
- `s_∞(K) = -(Σ_{μ<1} μ d_μ + d_1 + Σ_{μ>1} μ d_μ)` (`infinitySwan_eq_neg_slopeDim`);
- `r_I(K) = -Σ_{μ ∈ I} d_μ` and `s_I(K) = -Σ_{μ ∈ I} μ d_μ`
  (`infinitySlopeRank_eq_neg_slopeDim`, `infinitySlopeSwan_eq_neg_slopeDim`).

**Twisted Swan conductor** (`infinitySwan_tensor_fourierFibreKernel_eq`). Let `a₁ ≠ 0`.
`InfinityKernelLineStatement` for `ψ₁` gives an additive family `(χ_a)_{a ∈ k₁}` of characters
and an isomorphism of the kernel at `∞` with the line of `χ_{a₁}`, which has Swan conductor `1`.
The line is continuous with a finite model, transported from the local monodromy of the kernel
along the isomorphism. Part (i) of `SwanOneTensorStatement` for `V(K_{k₁})` and `χ_{a₁}`,
together with `InfinitySlopeBaseChangeStatement`, gives

`s_∞(K_{k₁} ⊗ L) = -(Σ_{μ<1} d_μ - s₁'(a₁) + Σ_{μ>1} μ d_μ)`,

where `s₁'(a₁) = slopeOneTwistedSwan k₁ ℓ K_{k₁} ψ₁ a₁ = -s(V_1 ⊗ L)`. With the first formula
and the slope form of `r(K)` (`stalkRank_arithmeticFourier_of_ne_zero`):

`r_z(K') = Σ deg(x) a_x(K) + d_1 + Σ_{μ>1} d_μ - Σ_{μ>1} μ d_μ + s₁'(a₁)`.

**Generic rank** (`genericRank_arithmeticFourier`). By `LocalTermsStatement` only finitely many
closed points `x` have `a_x(K') ≠ 0`. Put `N = 1 + d_1 + Σ_{a_x(K') ≠ 0} deg(x)`. Choose a finite
extension `k₁ ⊂ AlgebraicClosure k` of `k` with more than `N` elements
(`exists_finiteDimensional_lt_card`). The following parameters `a₁ ∈ k₁` are excluded:

- `a₁ = 0`;
- the set `S` of `exists_finset_slopeOneSwan_eq` (module `SlopeLineTwist`) for the family
  `(χ_a)` and `V(K_{k₁})`, with at most `dim V(K_{k₁})_1 = d_1` elements;
- the set `T` of parameters whose point `z(a₁)` has `a_{z(a₁)}(K') ≠ 0`. By the fibre bound of
  `FourierBaseChangePointsStatement`, `T` has at most `Σ_{a_x(K') ≠ 0} deg(x)` elements.

Some `a₁` is not excluded. Its point `z` is closed with `a_z(K') = 0`. `K'` is perverse, so
`CurvePerverseLissityStatement` gives `r_z(K') = r(K')`. Since `a₁ ∉ S`, `s(V_1 ⊗ L) = d_1`,
that is `s₁'(a₁) = -d_1` (`slopeOneTwistedSwan_eq_neg_of_concentrated`). The previous formula becomes

`r(K') = Σ deg(x) a_x(K) + Σ_{μ>1} d_μ - Σ_{μ>1} μ d_μ`.

**The forward formulas.** In the slope forms of `r_I` and `s_I`, this is (i)
(`genericRank_arithmeticFourier_eq`). Formula (ii) (`stalkRank_arithmeticFourier_of_ne_zero_eq`)
follows from the formulas for `r_z(K')` and `r(K')` with `r_{1}(K) = -d_1`. Formula (iii)
(`stalkRank_arithmeticFourier_origin_eq`) follows from the formula at the origin, the slope
forms of `r(K)` and `s_∞(K)`, and `Σ_{μ ∈ [0,1[} = Σ_{μ<1}` (no negative slopes).

**The inverse formulas.** `ArithmeticFourierInversionStatement` gives
`FTψ(FTψ(K)) ≅ (-1)^*K(-1)`, and `ReflectionTwistRankStatement` gives the ranks of the right
side. So `r(FTψ(K')) = r(K)` (`genericRank_arithmeticFourier_arithmeticFourier`), and
`r_x(FTψ(K')) = r_y(K)` for `y = -x` (`stalkRank_arithmeticFourier_arithmeticFourier`). `K'` is
perverse, so (i)–(iii) apply to `K'`.

- (i)' (`genericRank_eq_of_arithmeticFourier`) is (i) for `K'`.
- (ii)' (`stalkRank_eq_of_arithmeticFourier_of_ne_zero`): for `z` under `a₁ ≠ 0`, the reflection
  maps the point under `-a₁` to `z` (`FourierBaseChangePointsStatement`). So (ii) for `K'` at
  `-a₁` gives `r_z(K)`, with the twisted term `s₁'(K'_{k₁}, -a₁)`.
- (iii)' (`stalkRank_eq_of_arithmeticFourier_origin`) is (iii) for `K'`, since the reflection fixes
  the origin.

`fourierLocalRank_of_inputs` assembles the seven formulas.

## Comparison with Laumon's proof

Laumon (p. 158) computes `r_{s'}(K') = -χ_c(A ⊗ k̄, K ⊗ Lψ(xs'))` by proper base change and
applies the Grothendieck–Ogg–Shafarevich formula (2.2.1.2). With (2.1.2.7)(i) this gives (iii)
and (ii). For (i) he notes that for distinct parameters the parts of slope `< 1` of
`(F_{η_∞})_1 ⊗ Lψ(x a')` meet only in `0`, because `Lψ(x(a₁' - a₂'))_{η_∞}` has slope `1`
(2.1.2.8). So for almost every `a'` this part vanishes, and (2.1.2.7)(ii) gives (i) (p. 159). The
inverse formulas follow by involutivity of the Fourier–Deligne transform (1.3.2.3), p. 147.

The Lean proof follows this route with these differences:

- Laumon's proper base change step and the Grothendieck–Ogg–Shafarevich formula on `A` enter
  through `FourierStalkEulerCharacteristicStatement` and `AffineLineEulerPoincareStatement`. The
  identifications he leaves implicit are separate inputs: kernel twist, constant extension,
  points under rational points, reflection and twist.
- "Pour presque tout `a'`" is made quantitative. At most `d_1` nonzero parameters are
  exceptional (`exists_finset_slopeOneSwan_eq`). The parameter is chosen in a finite extension
  `k₁` large enough to also avoid the points where `K'` is not lisse.
- The equality `s(V_1 ⊗ L) = d_1` for a good parameter comes from the slope inclusions of
  `SwanOneTensorStatement` (`V_1 ⊆ ⊕_{μ≤1} B_μ` and `B_μ = 0` for `μ < 1` give `V_1 ⊆ B_1`). It
  does not use the criterion (2.1.2.7)(ii).
- The generic rank of `K'` is read off as a stalk rank at a point where `a_z(K') = 0`, through
  `CurvePerverseLissityStatement`.
- `InfinityKernelLineStatement` provides the characters of the kernels at `∞` only up to
  isomorphism. The proof uses their additivity and Swan conductors and never identifies the
  characters.

## Sources

G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987), 131–210: Théorème (1.3.2.3), p. 147; Proposition (2.1.2.7),
p. 153; Exemple (2.1.2.8), p. 154; Lemme (2.2.1.1), p. 155; (2.2.1.2), p. 156; (2.3.1) and
Proposition (2.3.1.1) with its proof, pp. 157–159.

The [affine-line geometry module](FourierLineFinitePointsProof.md) supplies the smooth relative dimension one instance for the affine line.
