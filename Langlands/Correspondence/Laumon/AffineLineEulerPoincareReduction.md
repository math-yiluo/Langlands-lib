# The reduction of the Grothendieck–Ogg–Shafarevich formula on the affine line

The module `Langlands.Correspondence.Laumon.AffineLineEulerPoincareReduction`, namespace
`Langlands.Henniart.Laumon`, proves `AffineLineEulerPoincareReductionStatement` (module
`Langlands.Correspondence.Laumon.AffineLineEulerPoincareInputs`). This is the implication

`AdicEulerPoincareStatement → LocalTermsStatement → OpenImmersionSheafSwanStatement →
InfinitySheafSwanStatement → AffineLineEulerPoincareStatement`,

in one universe `u`. The theorem `affineLineEulerPoincareReduction` proves it.

The target is the formula of Laumon 1987, (2.2.1.2), p. 156, for the extension by zero to `ℙ¹` of
a complex on the affine line, as used in the proof of (2.3.1.1), pp. 158–159. For a finite field
`k`, a prime `ℓ ≠ char k` and a bounded constructible complex `K` on `A = fourierLine k`,

`χ_c(A_k̄, K) = r(K) − Σ_x deg(x) · a_x(K) − s_∞(K)`,

the sum over the closed points `x` of `A`, with `a_x(K) = r(K) + s_x(K) − r_x(K)`
(`totalConductor`) and `s_∞(K) = infinitySwan k ℓ K`. The proof applies the second clause of
`AdicEulerPoincareStatement` to `L = j_!K` on the projective line `P = fourierDualCompletion k`,
where `j = fourierDualChart k : A → P` is the affine chart and `j_!` is
`boundedConstructibleOpenImmersionLowerShriek`, and compares each term with the corresponding term
for `K` on `A`.

## Declarations

| Declaration | Statement |
| --- | --- |
| `fourierDualCompletion_hom` | the structure morphism of `P` is that of `ℙ¹_k` |
| three instances | `P → Spec k` is smooth of relative dimension `1`, proper and geometrically connected |
| `fourierDualCompletion_genus` | `P` has genus `0`, over any field `k` |
| `compactEulerCharacteristic_fourierDualCompletion_unit` | `χ_c(P_k̄, ℚ̄_ℓ) = 2` for a finite field `k` |
| `sheafSwan_eq_of_iso` | isomorphic `ℓ`-adic sheaves on an integral scheme have the same Swan conductor at every point |
| `curveCohomologySheafMapIso` | isomorphic complexes have isomorphic cohomology sheaves `𝓗ⁿ` |
| `ladicSwan_infinityMonodromy_eq_of_iso` | isomorphic complexes on `A` have the same Swan conductor of the local monodromy at `∞` of `𝓗ⁿ` |
| `infinitySwan_eq_of_iso` | isomorphic complexes on `A` have the same `infinitySwan` |
| `openImmersionLowerShriekRestrictionIso` | `j^*j_!K ≅ K` for an open immersion `j` |
| `curveCohomologySheafLowerShriekRestrictionIso` | `j^*𝓗ⁿ(j_!K) ≅ 𝓗ⁿ(K)` |
| `genericRank_openImmersionLowerShriek` | `r(j_!K) = r(K)` for an open immersion of integral schemes |
| `stalkRank_openImmersionLowerShriek_eq_zero_of_not_mem_range` | `r_z(j_!K) = 0` at a closed point `z` outside the image of a quasi-compact open immersion `j` |
| `degreeOver_mul_stalkRank_openImmersionLowerShriek` | `deg(x) · r_x(j_!K) = Σ_{y ↦ x} deg(y) · r_y(K)` at a closed point `x` |
| `stalkRank_openImmersionLowerShriek_map` | `r_{j(y)}(j_!K) = r_y(K)` at a closed point `y` |
| `localSwanTerm_openImmersionLowerShriek_map` | `OpenImmersionSheafSwanStatement` gives `s_{j(y)}(j_!K) = s_y(K)` at a closed point `y` of a smooth curve |
| `QuasiCompact` instance for `(fourierDualChart k).left` | the affine chart is quasi-compact |
| `fourierDualInfinity_comp_hom` | `∞` is a section of `P → Spec k` |
| `fourierDualInfinity_mem_finitePoints` | `∞` is a closed point of `P` |
| `degreeOver_fourierDualInfinity` | `∞` has degree `1` over `k` |
| `fourierDualInfinityPoint`, `fourierDualChartPoint` | `∞` and the image of a closed point of `A`, as closed points of `P` |
| `fourierDualChartPoint_injective` | distinct closed points of `A` have distinct images |
| `compl_range_fourierDualChart` | the complement of the image of `j` is `{∞}` |
| `univ_finitePoints_fourierDualCompletion` | the closed points of `P` are `∞` and the images of the closed points of `A` |
| `fourierDualInfinityPoint_not_mem_range` | `∞` is not such an image |
| `finsum_finitePoints_fourierDualCompletion` | a finitely supported sum over the closed points of `P` is the term at `∞` plus the sum over the closed points of `A` |
| `localSwanTerm_fourierDualInfinity` | `InfinitySheafSwanStatement` gives `s_∞(j_!K) = infinitySwan k ℓ K` |
| `affineLineEulerPoincareReduction` | `AffineLineEulerPoincareReductionStatement` |

## The projective line

The three instances unfold `fourierDualCompletion k` to `ℙ¹_k → Spec k` composed with the
identity and use the corresponding instances of `ℙ¹`. For the genus, the relative differentials
of `ℙ¹_k` are isomorphic to the twist `𝒪(−2)`
(`ProjectiveLine.nonempty_relativeDifferentials_iso_twist`), whose `H⁰` is zero
(`ProjectiveLine.subsingleton_H_zero_twist_of_neg`); so the genus, the dimension of `H⁰` of the
differentials, is `0`. This argument works over any field; the Library lemma
`isConnectedCurve_smooth_proper_genus_zero` assumes an algebraically closed field and is not used.
Then `curveConstantEulerCharacteristic` gives `χ_c(P_k̄, ℚ̄_ℓ) = 2 − 2 · 0 = 2`.

## Generic stalks along an open immersion

The module imports `Langlands.Correspondence.Laumon.OpenImmersionFunctionField`, which gives, for
an open immersion `j : Y → X` of integral schemes and an `ℓ`-adic sheaf `G` on `X`, the
isomorphism of generic geometric stalks `(j^*G)_η̄ ≅ G_η̄` (`genericStalkOpenImmersionIso`).

## Invariance under isomorphism

`sheafSwan C ℓ F z` is a case split on the existence of a nonempty open on which `F` is lisse.
If `F ≅ G`, then `F` is lisse on an open if and only if `G` is. If there is such an open `U`,
both conductors are the point Swan conductors on `U` (`sheafSwan_eq_lissePointSwan`), which agree
for isomorphic lisse sheaves (`lissePointSwan_eq_of_iso`). Otherwise both are `0`. The statement
holds without further hypotheses.

For the local monodromy at `∞`, an isomorphism `K ≅ K'` of complexes on `A` gives an isomorphism
of the restrictions of `𝓗ⁿ` to the punctured end at `∞` (`infinityEndSheaf`). If these are lisse,
the field monodromy functor turns the isomorphism into an equivalence of representations, and
`ladicSwan_eq_of_equiv` gives equal Swan conductors. Otherwise both monodromies are the same
representation on the zero module, by the definition of `infinityMonodromy`. Summing over `n` gives
`infinitySwan_eq_of_iso`.

## Extension by zero along an open immersion

The unit of the adjunction `j_! ⊣ j^*`
(`boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction`) is an isomorphism; its
inverse is `j^*j_!K ≅ K`. With `curveCohomologySheafUpperStarIso` it gives
`j^*𝓗ⁿ(j_!K) ≅ 𝓗ⁿ(K)`. Taking generic stalks and using `genericStalkOpenImmersionIso` gives
`r(j_!K) = r(K)`.

For the stalk ranks, the Weil realization of `j_!K` is the derived extension by zero of the Weil
realization of `K` (`weilRealizationOpenImmersionIso`). At a closed point outside the image of
`j` its stalks vanish (`subsingleton_stalk_homologySheaf_derivedLowerShriek`), so `r_z(j_!K) = 0`.
At a closed point `x`, `WeilComplex.degreeOver_mul_stalkEuler_derivedLowerShriek` gives
`deg(x) · r_x(j_!K) = Σ_{y ↦ x} deg(y) · r_y(K)`. Since `j` is injective, the sum at `x = j(y)`
has the single term `deg(y) · r_y(K)`, and `deg j(y) = deg y` (`degreeOver_comp_of_isIso` and the
compatibility of `j` with the structure morphisms). Cancelling the nonzero degree gives
`r_{j(y)}(j_!K) = r_y(K)`.

For the Swan terms at `y`, `OpenImmersionSheafSwanStatement` applied to `𝓗ⁿ(j_!K)` on `X` gives
`sw_{j(y)}(𝓗ⁿ(j_!K)) = sw_y(j^*𝓗ⁿ(j_!K))`, and `sheafSwan_eq_of_iso` with
`j^*𝓗ⁿ(j_!K) ≅ 𝓗ⁿ(K)` gives `sw_y(𝓗ⁿK)`. Summing with signs gives `s_{j(y)}(j_!K) = s_y(K)`.

## The point at infinity and the closed points of `P`

`∞` is the value of the section `ProjectiveLine.infinity` of `P → Spec k`, so it is a closed point
of degree `1` (`mem_finitePoints_of_comp_eq_id`, `degreeOver_eq_one_of_comp_eq_id`). The image of
the affine chart is the complement of `{∞}` (`ProjectiveLine.compl_opensRange_affineChart_eq_singleton`).
A point of the image is closed in `P` if and only if its preimage is closed in `A`
(`mem_finitePoints_iff_of_isIso`). Hence the closed points of `P` are `∞` together with the
injective image of the closed points of `A`. A finitely supported sum over them splits by
`finsum_mem_insert'` and `finsum_mem_range`.

`InfinitySheafSwanStatement` applied to `L = j_!K` gives
`sw_∞(𝓗ⁿL) = Swan(infinityMonodromy k ℓ (j^*L) n)`, and
`ladicSwan_infinityMonodromy_eq_of_iso` with `j^*L ≅ K` replaces `j^*L` by `K`. Summing with
signs gives `s_∞(L) = infinitySwan k ℓ K`.

## The main theorem

Let `L = j_!K`. The second clause of `AdicEulerPoincareStatement` for `P` gives

`χ_c(P_k̄, L) = r(L) · χ_c(P_k̄, ℚ̄_ℓ) − Σ_z deg(z) · a_z(L)`.

The last clause of `LocalTermsStatement` for `P` says that `a_z(L) ≠ 0` for only finitely many
closed points `z`, so the sum splits into the term at `∞` and the sum over the closed points of
`A`. The terms are:

* `χ_c(P_k̄, L) = χ_c(A_k̄, K)` (`compactEulerCharacteristic_openImmersionLowerShriek`);
* `r(L) = r(K)` and `χ_c(P_k̄, ℚ̄_ℓ) = 2`;
* at `∞`: `deg(∞) · a_∞(L) = 1 · (r(K) + s_∞(K) − 0)`;
* at `j(y)`: `deg(j(y)) · a_{j(y)}(L) = deg(y) · a_y(K)`.

So `χ_c(A_k̄, K) = 2 r(K) − (r(K) + s_∞(K)) − Σ_y deg(y) · a_y(K)`, and `ring` closes the goal.
The characteristic of `k` is prime (`CharP.char_is_prime`); the declarations about `j^*j_!K`
take this as an instance argument.

## Hypotheses used

Only the second clause of `AdicEulerPoincareStatement` and the finiteness clause of
`LocalTermsStatement` are used, both for the proper curve `P`.
`OpenImmersionSheafSwanStatement` is used for `j : A → P`, and `InfinitySheafSwanStatement` for
complexes on `P`.
