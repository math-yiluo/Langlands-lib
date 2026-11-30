# Local terms of a shifted perverse sheaf on a curve

Module `Langlands.Correspondence.Laumon.CurvePerverseLocalTerms`, namespace
`Langlands.Henniart.Laumon`. It imports `Langlands.Correspondence.Laumon.CurvePerverseLissityInputs`,
`Langlands.GroupScheme.ReducedBaseSmooth.DimensionBridge` and, from weil-conjectures,
`WeilConjectures.AlgebraicGeometry.Curve.DivisorSequence` and
`WeilConjectures.DeligneLaumon.AffineLine.Perverse`.

It proves facts about the local terms of the module `EulerPoincare` (Laumon 1987, (2.2.1),
p. 155) for complexes whose Weil realization is perverse, as used in Lemme (2.2.1.1). Everything
in the file is proved. Some results assume `ClosedStalkVanishingStatement` or
`LocalTermsStatement` as hypotheses; their statements say so. All declarations use only the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Swan conductors

Laumon's Swan conductor of a representation `V` of the Galois group of a local field is
`s(V) = Σ_μ μ · dim V_μ`, the sum over the slopes `μ` (module `Slopes`, `ladicSwan`).

| Declaration | Statement |
|---|---|
| `slopeSummand_eq_bot_of_neg` | the slope summand `slopeSummand f A μ` is zero for `μ < 0` |
| `ladicSwan_nonneg` | `0 ≤ ladicSwan f A` |
| `lissePointSwan_nonneg` | the Swan conductor `lissePointSwan C ℓ U F z` of a lisse sheaf `F` on a nonempty open `U` is nonnegative at every point `z` |
| `sheafSwan_nonneg` | the Swan conductor `sheafSwan C ℓ F z` of an `ℓ`-adic sheaf is nonnegative |
| `lissePointSwan_eq_zero_of_isZero` | `lissePointSwan C ℓ U F z = 0` when the lisse sheaf `F` is zero |
| `isZero_genericStalk_of_isZero_restrict` | if the restriction of `F` to a nonempty open `U` is zero, then the generic geometric stalk `genericStalk ℓ C F` is zero |

Proofs. `slopeSummand` is defined by cases, and the case `μ < 0` gives `⊥`. Then
`ladicSwan` is a `finsum` of terms `μ · dim V_μ`: for `μ < 0` the summand is `⊥`, of dimension
zero, and for `μ ≥ 0` the term is nonnegative. `lissePointSwan` is `ladicSwan` of a local
monodromy when a completion choice exists and `0` otherwise, and `sheafSwan` is `lissePointSwan`
on a chosen lisse open when one exists and `0` otherwise; both are therefore nonnegative. For the
zero lisse sheaf the local monodromy is the stalk of a pullback of the zero sheaf, a zero module,
so every slope summand has dimension zero. For the generic stalk: the generic geometric point
`Spec K(C)^alg → C` factors through every nonempty open `U` (through `curveGenericPoint`), so
by `ProEtale.upperStarComp` the generic stalk of `F` is a stalk of `(U.ι)^* F`, which is zero.

## Closed points

`X` is a `k`-scheme locally of finite type over a finite field `k`.

| Declaration | Statement |
|---|---|
| `isClosed_singleton_of_mem_finitePoints` | a point with finite residue field is closed |
| `exists_finitePoint_mem` | every nonempty open of `X` contains a closed point |
| `isOpen_compl_image_finitePoints` | the complement of a finite set of closed points is open |
| `genericPoint_notMem_image_finitePoints` | if `X` is smooth of relative dimension one and integral, its generic point is not a closed point |
| `finitePointsComplement` | the complement of a finite set `S` of closed points, as an open of `X` |
| `mem_finitePointsComplement` | a closed point lies in `finitePointsComplement X hS` exactly when it is not in `S` |
| `nonempty_finitePointsComplement` | on a smooth integral curve, `finitePointsComplement X hS` is nonempty |

Proofs. The points with finite residue field are the closed points
(weil-conjectures' `Scheme.Hom.finitePoints_eq_closedPoints`). `X` is a Jacobson space
(Mathlib's `LocallyOfFiniteType.jacobsonSpace`), so every nonempty open contains a closed point
(`nonempty_inter_closedPoints`). A finite union of closed points is closed. For the generic
point: `X` has topological Krull dimension one
(`Langlands.GroupScheme.ReducedBaseSmooth.topologicalKrullDim_eq_of_smoothOfRelativeDimension`),
so its generic point is not in any set of closed points (weil-conjectures'
`IsCurve.genericPoint_notMem`).

## Complexes with perverse Weil realization

`X` is separated, quasi-compact and locally of finite type over `k`, and `K` is a bounded
constructible complex on `X`. The Weil realization of `K` is perverse when it satisfies
weil-conjectures' `WeilComplex.IsCurvePerverse`: its cohomology sheaves `𝓗ⁱ` vanish for
`i ∉ {-1, 0}`, `𝓗⁰` has finite support, and `𝓗⁻¹` has no nonzero subsheaf of finite support.
Write `d_i(z) = stalkDimension k ℓ X K i z` and `F = 𝓗⁻¹K`.

| Declaration | Statement |
|---|---|
| `stalkDimension_eq_zero_iff` | `d_i(z) = 0` exactly when `z` is not in `WeilSheaf.support` of `𝓗ⁱ` of the Weil realization |
| `stalkDimension_eq_zero_of_isCurvePerverse` | if the Weil realization is perverse, `d_i(z) = 0` for `i ≠ -1, 0` |
| `stalkRank_eq_of_isCurvePerverse` | if the Weil realization is perverse, `r_z(K) = -d_{-1}(z) + d_0(z)` |
| `exists_open_isZero_of_isCurvePerverse` | granting `ClosedStalkVanishingStatement`, for `X` a smooth integral curve and perverse Weil realization: there is a nonempty open `V` whose closed points are exactly those with `d_0(z) = 0`, such that `(V.ι)^* 𝓗ⁱK = 0` for every `i ≠ -1` |
| `genericRank_eq_of_isCurvePerverse` | under the same hypotheses, `r(K) = -dim genericStalk(F)` |
| `localSwanTerm_eq_of_isCurvePerverse` | granting also `LocalTermsStatement`: `s_z(K) = -sw_z(F)` at every point `z` |

Proofs. A finite-dimensional module is nonzero exactly when its dimension is positive, which
gives `stalkDimension_eq_zero_iff`; the support of a zero Weil sheaf is empty
(`WeilSheaf.support_eq_empty_of_isZero`). The signed sum `r_z(K) = Σ_i (-1)^i d_i(z)` therefore
has support in `{-1, 0}`. For `exists_open_isZero_of_isCurvePerverse`, `V` is the complement of
the finite support of `𝓗⁰`, nonempty by `nonempty_finitePointsComplement`; at its closed points
`d_i(z) = 0` for every `i ≠ -1`, so `ClosedStalkVanishingStatement` gives `(V.ι)^* 𝓗ⁱK = 0`.
Then the generic stalks of `𝓗ⁱK` vanish for `i ≠ -1` (`isZero_genericStalk_of_isZero_restrict`),
which leaves the term `i = -1` in `r(K) = Σ_i (-1)^i dim genericStalk(𝓗ⁱK)`. Likewise
`s_z(K) = Σ_i (-1)^i sw_z(𝓗ⁱK)`: for `i ≠ -1` the sheaf `𝓗ⁱK` is zero, hence lisse, on `V`, so
by the clause of `LocalTermsStatement` that computes `sheafSwan` on any lisse nonempty open,
`sw_z(𝓗ⁱK) = lissePointSwan` of the zero sheaf on `V`, which is `0`.

These formulas are the computation behind Laumon's proof of Lemme (2.2.1.1) (p. 155): for a
perverse `K`, `r(K) = -r(F)`, `r_z(K) = -dim F_z̄ + dim 𝓗⁰(K)_z̄` and `s_z(K) = -sw_z(F)`, by the
additivity in (2.2.1) that defines the local terms of complexes.
