# Reduction of the transform of an extension by zero to its inputs

The module `Langlands.Correspondence.Laumon.FourierZeroExtensionReductionProof` proves
`Langlands.Henniart.Laumon.FourierZeroExtensionRanksReductionStatement` of
`Langlands.Correspondence.Laumon.FourierZeroExtensionInputs` (theorem
`fourierZeroExtensionRanks_of_inputs`). That statement says that `LocalTermsStatement`,
`ZeroExtensionLocalTermsStatement`, `FourierLocalRankStatement`,
`FourierLissityAtFinitePointsStatement` and the seven statements of `FourierZeroExtensionInputs`
together imply `FourierZeroExtensionRanksStatement` (module
`Langlands.Correspondence.Laumon.FourierRanks`). That is Corollaire (2.3.1.3) of G. Laumon,
*Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil*, Publ.
Math. IHÉS 65 (1987), p. 159. Laumon deduces it from Proposition (2.3.1.1), pp. 158–159, and
Corollaire (2.3.1.2), p. 159. The proof here follows that deduction.

The notation is that of `FourierRanks`. `k` is a finite field, `ℓ ≠ char k` a prime, `ψ ≠ 1`,
`A = fourierLine k`, `𝔾_m = gmOpen k`, `j : 𝔾_m → A` the inclusion and `F` a lisse sheaf on
`𝔾_m`. Further `K = j_!F[1]` (`zeroExtendedShift k ℓ F`), `K' = FTψ(K)`
(`boundedConstructibleArithmeticFourier k ℓ ψ`), `M = K'[-1]` and
`V = infinityMonodromy k ℓ K (-1)`. The rank of `F` is `r(F)` (`lisseRank`) and
`s_0(F) = lissePointSwan … F (fourierPoint k 0)`. The module also uses the lemmas of
`Langlands.Correspondence.Laumon.CurveLocalTermsShift` on the local terms of a shifted complex.

## Proof

1. **The monodromy at `∞`.** The map `puncturedEndToLine k .infinity` from the punctured trait
   `Spec (endField k)` at `∞` to `A` factors through `𝔾_m` as
   `puncturedEndToGm k .infinity ≫ j` (`puncturedEndToGm_comp_ι`, from
   `IsOpenImmersion.lift_fac`). With `curveCohomologySheafShiftIso` the pullback of
   `𝓗ⁿ(j_!F[1])` to the punctured trait is that of `𝓗¹⁺ⁿ(j_!F)` along this composite
   (`infinityEndSheafZeroExtendedIso`). `ZeroExtensionPullbackStatement` makes it zero for
   `n ≠ -1` (`isZero_infinityEndSheaf_zeroExtendedShift`) and the pullback of `F` for `n = -1`
   (`nonempty_infinityEndSheaf_iso`). So the monodromy at `∞` of `K` is zero in every degree
   `n ≠ -1` (`subsingleton_infinityMonodromy`). In degree `-1` it is isomorphic to
   `infinityLisseMonodromy k ℓ F` (`nonempty_infinityMonodromy_iso`). That is the monodromy of
   the pullback of `F` to `Spec (endField k)`, restricted along `completionRestriction k` to the
   absolute Galois group of `k((1/x))`. Its dimension is `r(F)` by
   `LisseMonodromyRankStatement` (`finrank_infinityLisseMonodromy`).
2. **Its slope decomposition.** `infinityLisseMonodromy k ℓ F` is continuous and defined over a
   finite extension of `ℚ_ℓ`. These properties hold for the field monodromy
   (`isLadicContinuous_fieldMonodromyRepresentation`,
   `isLadicDefinedOverFiniteExtension_fieldMonodromyRepresentation`) and pass to the
   restriction along the continuous map `completionRestriction k`
   (`henselianCompletionGalois`). Since `ℓ` is invertible in the residue field `k` of
   `k((1/x))` (`natCast_ne_zero_laurentSeries_residueField`), `slopesExact` (module
   `Langlands.Correspondence.Laumon.SlopesProof`) applies (`infinityLisseMonodromy_slopes`).
   It gives finitely many slopes, the internal direct sum of the slope summands, and the
   criterion that wild inertia acts trivially exactly when all slopes are `0`.
3. **Slope sums.** The section `SlopeSums` proves the following. When the slopes outside a set
   `I` have zero summands, the dimensions of the summands with slopes in `I` add up to the
   dimension (`finsum_mem_finrank_slopeSummand`, from `Langlands.InternalSum.finrank_eq_sum_inf`
   and Laumon (2.1.2.4), p. 152). The Swan conductor `ladicSwan` is then the sum over `I`
   (`finsum_mem_slope_mul_finrank`). The sums over a set without slopes vanish. There are no
   negative slopes (`slopeSummand_of_neg`, module
   `Langlands.Correspondence.Laumon.SlopeSummandTwist`). By step 1 only degree `-1`
   contributes to the signed slope rank and Swan conductor of `K` at `∞`, with the sign
   `(-1)⁻¹ = -1`. So `infinitySlopeRank k ℓ K I = -Σ_{μ ∈ I} dim W_μ` and
   `infinitySlopeSwan k ℓ K I = -Σ_{μ ∈ I} μ dim W_μ`, where `W = infinityLisseMonodromy k ℓ F`
   (`infinitySlopeRank_zeroExtendedShift`, `infinitySlopeSwan_zeroExtendedShift`).
4. **The line.** `A` is smooth of relative dimension `1` (instance
   `fourierLine_smoothOfRelativeDimension`, from `affineLine.smoothOfRelativeDimension_one`),
   and `𝔾_m` has a point (`gmOpen_nonempty_points`). The origin is not in `𝔾_m`
   (`fourierPoint_zero_notMem_gmOpen`). It lies in the image of the zero section
   (`rationalPointHom_zero_eq`), which is disjoint from `𝔾_m` by
   `isCompl_fourierOrigin_punctured`.
5. **Perversity.** `K` is perverse by `ZeroExtensionPerverseStatement` for `X = A` and
   `U = 𝔾_m` (`isCurvePerverse_zeroExtendedShift`). `arithmeticFourierWeilComparison` (module
   `Langlands.Correspondence.Laumon.FourierWeilComparisonProof`) identifies the Weil
   realization of `K'` with the Weil transform of that of `K`. That transform preserves
   perversity (`AlgebraicGeometry.isCurvePerverse_fourierTransform_obj_iff`), so `K'` is
   perverse (`isCurvePerverse_fourier_zeroExtendedShift`).
6. **The conductor sum.** `Σ_x deg(x) a_x(K) = -(r(F) + s_0(F))`
   (`conductorSum_zeroExtendedShift`). By `FourierLineFinitePointsStatement` the origin is a
   closed point of degree `1` and the only point outside `𝔾_m`. `totalConductor_shift`
   (which uses `LocalTermsStatement`) gives `a_z(j_!F[1]) = -a_z(j_!F)`. By
   `ZeroExtensionLocalTermsStatement`, `a_z(j_!F) = 0` for `z ∈ 𝔾_m` and
   `a_0(j_!F) = r(F) + s_0(F)`.
7. **Tameness at `∞`.** `completionRestriction_mem_endWildInertia` shows that
   `completionRestriction k` maps the wild inertia of `k((1/x))` into `endWildInertia k`. By
   clause 4 of `henselianCompletionRamification` (module
   `Langlands.Correspondence.Laumon.CompletionRamificationProof`), an image element fixes the
   maximal unramified subextension `endUnramifiedField k`, which contains the constants
   `endConstants k`. It also fixes the `N`-th roots of the uniformizer for `N` prime to the
   characteristic. The constants and these roots generate the tame closure `endTameField k`,
   whose fixing subgroup is `endWildInertia k`. An automorphism that fixes generators fixes the
   field they generate (`AlgEquiv.eq_self_of_mem_adjoin`). So if `F` is tame at `∞`, the wild
   inertia of `k((1/x))`
   acts trivially on `W` (`infinityLisseMonodromy_wild_trivial`). By step 2 all slopes of `W`
   are then `0` (`slopeSummand_infinityLisseMonodromy_of_tame`), and `ladicSwan W = 0`
   (`ladicSwan_infinityLisseMonodromy_of_tame`; Laumon, (2.1.4), p. 154).
8. **Lissity at closed points.** Suppose the slope-`1` summand of `V` is zero. A closed point
   `z ∈ 𝔾_m` is `fourierBaseChangePoint k k₁ a₁` for a finite field `k₁ ⊃ k` and `a₁ ≠ 0`
   (`FourierLineFinitePointsStatement`). By
   `FourierZeroExtensionInfinitySlopeBaseChangeStatement` the slope-`1` summand of the monodromy
   of `K_{k₁}` has the dimension of that of `V`, so it is zero. The
   first clause of `FourierLissityAtFinitePointsStatement` then makes `K'` lisse at `z`
   (`isLisseAtPoint_fourier_of_mem_gmOpen`). If all slopes of `V` are `> 1`, `K'` is also
   lisse at the origin by the second clause, since `V_{[0,1[} = 0`. So it is lisse at every
   closed point of `A` (`isLisseAtPoint_fourier_of_slopes_gt_one`).
9. **Shift by `-1`.** If the cohomology sheaves of `K'` on `𝔾_m` (or on `A`) are lisse and
   vanish outside degree `-1`, those of `M = K'[-1]` are lisse and vanish outside degree `0`
   (`lisse_shift_neg_one_of_open`, `lisse_shift_neg_one`, from
   `curveCohomologySheafShiftIso`). Also `r(M) = -r(K')` and `r_z(M) = -r_z(K')`
   (`genericRank_shift_neg_one`, `stalkRank_shift_neg_one`).
10. **Slopes `< 1`** (`fourierZeroExtension_of_slopes_lt_one`). All slopes of `W` lie in
    `[0, 1[`. Clause (i) of `FourierLocalRankStatement`,
    `r(K') = Σ_x deg(x) a_x(K) - r_{]1,∞[}(K) + s_{]1,∞[}(K)`, gives `r(K') = -(r(F) + s_0(F))`
    by steps 3 and 6. Clause (iii),
    `r_{0'}(K') = r(K') - r_{[0,1[}(K) + s_{[0,1[}(K)`, gives
    `r_{0'}(K') = r(K') + r(F) - s(V)`. The isomorphism of step 1 identifies `ladicSwan` of `W`
    with that of `V` (`ladicSwan_congr`). The first clause of `PerverseLisseOpenStatement`, with
    step 8, makes `K'` lisse on `𝔾_m` and zero there outside degree `-1`. Step 9 gives
    `r(M) = r(F) + s_0(F)` and `r_{0'}(M) = s_0(F) + s(V)`. This origin formula comes from
    clause (iii) and is the corrected origin formula of `FourierZeroExtensionRanksStatement`.
    The page of `FourierRanks` explains the misprint in the printed origin formula of (i).
11. **Slopes `> 1`** (`fourierZeroExtension_of_slopes_gt_one`). All slopes of `W` lie in
    `]1, ∞[`. Clause (i) gives `r(K') = -(r(F) + s_0(F)) + r(F) - s(V) = -s_0(F) - s(V)`. The
    second clause of `PerverseLisseOpenStatement`, with step 8, makes `K'` lisse on `A` and zero
    outside degree `-1`. So `M` is lisse on `A` in degree `0` and `r(M) = s_0(F) + s(V)`.
12. **Assembly** (`fourierZeroExtensionRanks_of_inputs`). The five clauses of
    `FourierZeroExtensionRanksStatement` are the following.
    - Case 1 (slopes `< 1`) is step 10.
    - Case 2 (`F` tame at `∞`) is step 10 with `s(V) = 0`. Step 7 and the isomorphism `V ≅ W`
      (`slopeSummand_eq_bot_iff_of_iso`) show that all slopes of `V` are `0 < 1`.
    - Case 3 (`F` tame at `0`, slopes `< 1`) is step 10 with `s_0(F) = 0` by
      `TameZeroSwanStatement`. Its rank equation is stated in `ℤ` and follows by casting.
    - Case 4 (slopes `> 1`) is step 11.
    - Case 5 (`F` tame at `0`, slopes `> 1`) is step 11 with `s_0(F) = 0`.

The [affine-line geometry module](FourierLineFinitePointsProof.md) supplies the smooth relative dimension one instance for the affine line.
