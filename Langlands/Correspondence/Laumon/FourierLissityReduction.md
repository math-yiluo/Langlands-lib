# Laumon's Corollaire (2.3.1.2) from the conductor formulas

`FourierLissityAtFinitePointsReductionStatement` is the implication

```
CurvePerverseLissityStatement → FourierLocalRankStatement → SwanOneTensorStatement →
  PerverseInfinityDegreeStatement → InfinitySlopeBaseChangeStatement →
  InfinityKernelLineStatement → FourierLissityAtFinitePointsStatement
```

at the universe `u` of the finite fields, with `SwanOneTensorStatement` at the universes
`u, u, u, u + 1` of `k((1/x))`, its separable closure, its Galois group and the carriers of the
local monodromies. The theorem `fourierLissityAtFinitePoints_of_conductorFormulas` proves it.

The conclusion `FourierLissityAtFinitePointsStatement` (module
`Langlands.Correspondence.Laumon.FourierRanks`) is Laumon 1987, Corollaire (2.3.1.2), p. 159:
for `ψ ≠ 1` and `K` on `A` with perverse Weil realization, `K' = FTψ(K)` is lisse at the closed
point under a rational point `a₁ ≠ 0` of `A'_{k₁}` if and only if `V_1 = 0` or
`(V_1 ⊗ Lψ∘Tr(a₁ x))^{G^{1-ε}} = 0` for some `ε ∈ [0, 1/r(V_1)[`, where `V_1` is the slope-one
summand of `(𝓗⁻¹K_{k₁})_{η_∞}`; and `K'` is lisse at the origin if and only if
`V = (𝓗⁻¹K)_{η_∞}` has no slope `< 1`. Laumon deduces it from Lemme (2.2.1.1), p. 155
(`CurvePerverseLissityStatement`), Proposition (2.3.1.1), pp. 158–159
(`FourierLocalRankStatement`, formulas (ii) and (iii)) and Proposition (2.1.2.7)(ii),
pp. 153–154 (`SwanOneTensorStatement`, module `Langlands.Correspondence.Laumon.SlopeCalculus`).

The three further premises are the statements of the module
`Langlands.Correspondence.Laumon.InfinityMonodromyProperties`. `FourierLocalRankStatement` is
in signed form: its invariants at `∞` are alternating sums over all degrees `n` of `K`, while
Corollaire (2.3.1.2) speaks of `𝓗⁻¹K`, and its twisted Swan conductor is computed over `k₁`.
`PerverseInfinityDegreeStatement` (Laumon (2.2.1), p. 155) removes the degrees `n ≠ -1`;
`InfinitySlopeBaseChangeStatement` compares slope dimensions over `k₁` with those over `k`; and
`InfinityKernelLineStatement` (Laumon, Exemple (2.1.2.8), p. 154) identifies the kernel
`Lψ∘Tr(a₁ x)` at `∞` with the line of a character of Swan conductor `1`, the hypothesis on `L`
in Proposition (2.1.2.7).

## Points, characters and perversity

* `fourierPoint_mem_finitePoints`: the point `a` of `A` given by `a ∈ k` has a finite residue
  field when `k` is finite, since the rational point is a section of `A → Spec k`
  (`Scheme.Hom.mem_finitePoints_of_comp_eq_id`). `fourierBaseChangePoint_mem_finitePoints`: the
  image in `A` of a rational point of `A_{k₁}` also has a finite residue field
  (`Scheme.Hom.map_mem_finitePoints`). These give the elements of `finitePoints` at which the
  formulas are evaluated.
* `traceCharacter_ne_one`: for finite fields `k ⊂ k₁`, `ψ ∘ Tr_{k₁/k} ≠ 1` when `ψ ≠ 1`, because
  the trace is surjective (`Algebra.trace_surjective`).
* `natCast_ne_zero_residue_laurentSeries`: `ℓ ≠ 0` in the residue field of `k((1/x))`, which is
  `k` (`LocalField.Laurent.residueEquiv`), when `ℓ` is not the characteristic of `k`. This is the
  hypothesis on `ℓ` in `SwanOneTensorStatement` and `SlopesExactStatement`.
* `isCurvePerverse_boundedConstructibleArithmeticFourier`: `K'` has perverse Weil realization.
  The Weil realization of `K'` is isomorphic to the Fourier transform of the Weil realization of
  `K` (`arithmeticFourierWeilComparison`, module
  `Langlands.Correspondence.Laumon.FourierWeilComparisonProof`), which is perverse for `ψ ≠ 1`
  by `AlgebraicGeometry.isCurvePerverse_fourierTransform_obj_iff` of weil-conjectures; the
  perversity condition is invariant under isomorphism.

## Proposition (2.1.2.7)(ii) for `V_1 ⊗ L`

`slopeOneTwisted_eq_iff` restates the equality case of `SwanOneTensorStatement` (its last
clause) for the tensor product `A ⊗ L` with a representation `L` isomorphic to a character line
`ladicCharacterLine χ` with `s(χ) = 1`, both continuous with a finite model: with
`W = slopeSummand f A 1`, the sum `Σ_μ μ · dim (slopeSummand f (A ⊗ L) μ ⊓ (W ⊗ L))` equals
`dim W` if and only if `W = 0` or `(W ⊗ L) ⊓ (A ⊗ L)^{G^{1-ε}} = 0` for some
`ε ∈ [0, 1/dim W[`. The quantities on `A ⊗ L` are carried to those on the twist of `A` by `χ`
with `finrank_slopeSummand_inf_range_tprod` and `range_tprod_inf_fixedVectors_eq_bot_iff`
(module `Langlands.Correspondence.Laumon.TensorCharacterLine`). If `W = 0`, both sides hold:
every term of the sum is `0` and so is `dim W`. Otherwise `SwanOneTensorStatement` applies; the
continuity and the finite model of the line come from those of `L` through the isomorphism
(`IsLadicContinuous.of_equiv`, `IsLadicDefinedOverFiniteExtension.of_equiv`).

## Reduction to degree `-1`

* `finsum_negOnePow_int`, `finsum_negOnePow_real`: an alternating sum `Σ_n (-1)ⁿ g(n)` whose
  terms vanish for `n ≠ -1` equals `-g(-1)`.
* `finrank_slopeSummand_eq_zero`: the slope summands of a zero-dimensional local monodromy are
  zero-dimensional.
* `infinitySlopeRank_eq_neg`, `infinitySlopeSwan_eq_neg`: for `K` with perverse Weil
  realization, `r_I(K) = -Σ_{μ ∈ I} dim V_μ` and `s_I(K) = -Σ_{μ ∈ I} μ · dim V_μ`, with
  `V = (𝓗⁻¹K)_{η_∞}`, by `PerverseInfinityDegreeStatement`.
* `infinitySlopeRank_one_eq`: `r_{1}(K) = -dim V_1`, where `V_1` is now the slope-one summand of
  `(𝓗⁻¹K_{k₁})_{η_∞}` over `k₁((1/x))`, by `InfinitySlopeBaseChangeStatement` in degree `-1`.
* `slopeOneTwistedSwan_eq_neg`: `slopeOneTwistedSwan` of `K_{k₁}` is minus its term in degree
  `-1`. In a degree `n ≠ -1` the slope-one summand of `(𝓗ⁿK_{k₁})_{η_∞}` has the dimension of
  the one over `k` (`InfinitySlopeBaseChangeStatement`), which is `0`
  (`PerverseInfinityDegreeStatement`), so the image of `V_1 ⊗ L → V ⊗ L` in that degree, of
  dimension at most `dim V_1 · dim L`, is zero, and so is every term.

## The two local criteria

* `neg_slopeOneTwistedSwan_eq_iff`: for `a₁ ≠ 0`, `-slopeOneTwistedSwan(K_{k₁}, ψ ∘ Tr, a₁)`
  equals `dim V_1` if and only if `V_1 = 0` or
  `slopeOneTwistedSubspace ⊓ (V ⊗ L)^{G^{1-ε}} = 0` for some `ε ∈ [0, 1/dim V_1[`, with
  `V = (𝓗⁻¹K_{k₁})_{η_∞}` and `L = Lψ∘Tr(a₁ x)_{η_∞}`. After `slopeOneTwistedSwan_eq_neg`, this
  is `slopeOneTwisted_eq_iff` over `K = k₁((1/x))`, with `f` the identity of its absolute Galois
  group (an embedding whose range contains the inertia group), the character `χ a₁` and the
  isomorphism `L ≅ ladicCharacterLine (χ a₁)` given by `InfinityKernelLineStatement` for the
  nontrivial character `ψ ∘ Tr`, and the continuity and finite models of `V` and `L` given by
  `infinityMonodromy_ladic` (module `Langlands.Correspondence.Laumon.InfinityMonodromyLadic`).
* `infinitySlopeRank_eq_infinitySlopeSwan_iff`: `r_{[0,1[}(K) = s_{[0,1[}(K)` if and only if
  `V_μ = 0` for every `μ < 1`. By `infinitySlopeRank_eq_neg` and `infinitySlopeSwan_eq_neg` the
  difference is `-Σ_{μ ∈ [0,1[} (1 - μ) dim V_μ`. The slopes of `V` form a finite set
  (`slopesExact`, module `Langlands.Correspondence.Laumon.SlopesProof`, applicable since `V` is
  continuous with a finite model), so both sums are finite sums over the slopes in `[0, 1[`,
  whose terms `(1 - μ) dim V_μ` are nonnegative. The difference vanishes if and only if
  `dim V_μ = 0` for each slope `μ ∈ [0, 1[`; summands with `μ < 0` are zero by definition
  (`slopeSummand_of_neg`).

## The theorem

`fourierLissityAtFinitePoints_of_conductorFormulas` proves the target as follows. The line
`fourierLine k` is smooth of relative dimension `1` over `k`
(`AffineSpace.smoothOfRelativeDimension_over`), and its other properties required by
`CurvePerverseLissityStatement` are instances. Since `K'` has perverse Weil realization, by
`CurvePerverseLissityStatement` `K'` is lisse at a closed point `z` if and only if the total
conductor `a_z(K')` vanishes, that is, if and only if `r_z(K') = r(K')`.

1. At the point `z` under `a₁ ≠ 0`, formula (ii) of `FourierLocalRankStatement` reads
   `r_z(K') = r(K') - r_{1}(K) + slopeOneTwistedSwan`, so `r_z(K') = r(K')` if and only if
   `slopeOneTwistedSwan = r_{1}(K) = -dim V_1` (`infinitySlopeRank_one_eq`), which is
   `neg_slopeOneTwistedSwan_eq_iff`.
2. At the origin, formula (iii) reads `r_0'(K') = r(K') - r_{[0,1[}(K) + s_{[0,1[}(K)`, so
   `r_0'(K') = r(K')` if and only if `r_{[0,1[}(K) = s_{[0,1[}(K)`, which is
   `infinitySlopeRank_eq_infinitySlopeSwan_iff`.

## Declarations used

The module imports `Langlands.Correspondence.Laumon.InfinityMonodromyProperties`,
`Langlands.Correspondence.Laumon.InfinityMonodromyLadic`,
`Langlands.Correspondence.Laumon.TensorCharacterLine`,
`Langlands.Correspondence.Laumon.SlopesProof`,
`Langlands.Correspondence.Laumon.SlopeSummandTwist` and
`Langlands.Correspondence.Laumon.FourierWeilComparisonProof`. Of weil-conjectures it uses
`AlgebraicGeometry.isCurvePerverse_fourierTransform_obj_iff`. The theorem
`fourierLissityAtFinitePoints_of_conductorFormulas` depends only on `propext`,
`Classical.choice` and `Quot.sound`. The file does not prove `CurvePerverseLissityStatement`,
`FourierLocalRankStatement`, `SwanOneTensorStatement` or the three statements of
`InfinityMonodromyProperties`, and so does not prove `FourierLissityAtFinitePointsStatement`
itself.

The [affine-line geometry module](FourierLineFinitePointsProof.md) supplies the finite-residue-field lemma for rational points.
