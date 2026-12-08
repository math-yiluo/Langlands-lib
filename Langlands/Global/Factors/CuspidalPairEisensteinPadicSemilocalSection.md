# Shahidi source sections at finitely many finite places

The module `Langlands.Global.Factors.CuspidalPairEisensteinPadicSemilocalSection` proves that a
height-twisted cuspidal-pair section, restricted to the matrices supported at a finite set `S` of
finite places, is a finite sum of multilinear functionals evaluated at Shahidi source sections at
the places of `S`, times the determinant characters at those places. It is the analogue for
finitely many places of the one-place expansion of
`Langlands.Global.Factors.CuspidalPairEisensteinPadicSection`. Its declarations live in the
namespace `Langlands.Global.CuspidalPairEisenstein.Semilocal`.

## The main statement

Let `D` and `Dd` be cuspidal spectral presentations of a cuspidal realization `T` of rank `r + 1`
and of the dual of a cuspidal realization `T'` of rank `t + 1`, write `N = r + t + 2`, and let `S`
be a finite set of finite places. For a finite place `v`, `PairSpace D Dd v` is the tensor product
`π_v ⊗ π'_v` of the local factors `D.localFactor v` and `Dd.localFactor v`, and
`PadicSourceSpace D Dd v s` (from `CuspidalPairEisensteinPadicSection`) is the space of Shahidi
source sections at `v` for the canonical p-adic data of the completion `F_v`.

`PadicSemilocalSectionExpansionStatement D Dd S φ s h` says: there are `d : ℕ`, families
`f : Fin d → ∀ v : S, PadicSourceSpace D Dd v s` and multilinear functionals
`Λ : Fin d → MultilinearMap ℂ (fun v : S => PairSpace D Dd v) ℂ` such that for every family
`y : ∀ v : S, GL_((r+1)+(t+1))(F_v)`

`twisted φ s (blockSemilocal r t S y * h)
  = (∏ v : S, determinantTwist v s (y v)) · ∑ j, Λ j (fun v => shahidiSourceEval … (f j v) (y v))`.

Here `blockSemilocal r t S y` (from `CuspidalPairEisensteinPadicSemilocalSlice`) is the adelic
matrix with component `y v`, reindexed to size `N`, at each place `v ∈ S` and the identity at all
other places, and `shahidiSourceEval` evaluates a source section at a point of the local group.
The functionals `Λ j` do not depend on `y`, and the families `f j` are the same at every `y`.

`exists_padic_semilocal_sections` proves the statement for every cuspidal-pair section `φ`
(`IsSection T T' φ`) with `HasFiniteSliceSpan D.finiteSlice.subspace Dd.finiteSlice.subspace φ`,
every `s : ℂ` and every adelic matrix `h` whose components at all places of `S` are the identity.

## Auxiliary constructions

*Regrouping tensor products.* `pairInterchange U` identifies `⨂_a ⨂_{i : Fin 2} U a i` with
`⨂_{i : Fin 2} ⨂_a U a i` (`pairInterchange_tprod`) and is natural for families of
endomorphisms (`pairInterchange_map`). `regroupEquiv U Q W e` identifies
`(⨂_a ⨂_i U a i) ⊗ (⨂_i Q i)` with `⨂_i W i`, through `⨂_i ((⨂_a U a i) ⊗ Q i)` and given
isomorphisms `e i : (⨂_a U a i) ⊗ Q i ≃ W i`; `regroupEquiv_map` says that it carries
endomorphisms acting factorwise on the first tensor factor to endomorphisms acting on the `W i`,
whenever each `e i` intertwines them. `binaryLinearEquiv_map`, `pairTensorEquiv_comp_map` and
`blockTensor_eq_map` are the naturality facts used along the way.

*Separating the places of `S`.* For a finite tensor presentation `P` of a finite realization `C`
and a finite set `A` of finite places, `semilocalEquiv P A` identifies
`(⨂_{v ∈ A} V_v) ⊗ (restricted tensor product over the places outside A)` with the space of `C`,
by `RestrictedTensor.finiteSeparation`. `finiteSeparation_comp_localInclusion` and
`semilocalEquiv_comp_slot` show that the local action at a place `v ∈ A` becomes the action on
the factor `v` alone (`Induction.TensorSections.slot`). `semilocalTail D S` is the complementary
restricted tensor product. `separationEquiv D Dd S` is `regroupEquiv` applied to the two
presentations: it identifies `(⨂_{v ∈ S} PairSpace D Dd v) ⊗ (tails)` with the finite slice
tensor `⨂_i pairCarrier S₁.Space S₂.Space i`, and `separationEquiv_action` shows that it
intertwines the action of a local Levi element at a place of `S` on the factor at that place
with `finiteSliceAction` (written as a factorwise map in `finiteSliceAction_eq_map`).

*Determinant characters.* `semilocalTwist S s y` is `∏ v : S, determinantTwist v s (y v)`; it
never vanishes (`semilocalTwist_ne_zero`) and changes by the factor at one place when `y` is
changed at that place (`semilocalTwist_update`).

*The normalized slice.* `normalizedSemilocalSlice S hφ hspan s k₀ y` is
`(semilocalTwist S s y)⁻¹ • semilocalSlice S hφ hspan s k₀ y`, the semilocal slice of
`CuspidalPairEisensteinPadicSemilocalSlice` with the determinant characters at `S` removed.
`normalizedSemilocalSlice_covariant` says that left multiplication of `y v` by a local parabolic
element `p` multiplies it by `sourceCovarianceScalar v s p` and applies `finiteSliceAction` of the
Levi projection of `p`; the factor `levFactor` of the unnormalized slice is split as the
determinant character of `p` times `sourceCovarianceScalar v s p`, from the two-block formula for
the modulus character. `normalizedSemilocalSlice_right_invariant` gives open subgroups `J v`,
contained in the integral subgroups, under which the normalized slice is right invariant at each
place of `S` when `k₀` has identity components at the places of `S`; the determinant characters
are trivial on integral elements.

## Proof of `exists_padic_semilocal_sections`

1. By `exists_parabolic_compact_away_finset`, `h = p k` with `p` in the adelic parabolic subgroup
   and `k` in the standard compact subgroup, both with identity components at the places of `S`.
   Then `blockSemilocal r t S y` commutes with `p`, so
   `blockSemilocal r t S y * h = n · m · (blockSemilocal r t S y * k)` with `n` unipotent and `m`
   the Levi part of `p`. Unipotent invariance of `twisted φ s` removes `n`, and
   `semilocalSlice_spec` writes the value at `m · (blockSemilocal r t S y * k)` as
   `levFactor s M` times the evaluation at `M` of `semilocalSlice S hφ hspan s k y`, where `M` is
   the Levi projection of `p`.
2. The slice is `semilocalTwist S s y` times the normalized slice, and the normalized slice is the
   image under `separationEquiv` of a function `Ψ` of `y` with values in
   `(⨂_{v ∈ S} PairSpace D Dd v) ⊗ (tails)`. By `normalizedSemilocalSlice_covariant` and
   `separationEquiv_action`, `Ψ` is covariant at each place `v ∈ S` for Shahidi's twisted action
   of the local parabolic subgroup on `π_v ⊗ π'_v` (the action of the Levi projection twisted by
   the half modulus and the characters `|det|^{± s/2}`), and by
   `normalizedSemilocalSlice_right_invariant` it is right invariant under the subgroups `J v`.
3. The double coset spaces `P_v \ GL_N(F_v) / J_v` are finite: the local Iwasawa decomposition
   `FiniteAdelicGL.exists_local_parabolic_mul_integral` maps the integral subgroup onto them, and
   a function on the integral subgroup that is right invariant under an open subgroup has finite
   range (`finite_range_on_localIntegral`). So `Induction.TensorSections.exists_sum_tprod_sections`
   writes `Ψ y = ∑ k, (⨂ₜ v, f k v (y v)) ⊗ₜ q k` with each `f k v` covariant and right invariant
   under `J v`.
4. Each `f k v` is a smooth section of Shahidi's induced representation:
   `Induction.smoothFunctionOf` makes it an element of `PadicSourceSpace D Dd v s` whose
   evaluation is `f k v`.
5. The functional `Λ k` is the multilinear map
   `x ↦ levFactor s M · finiteSliceEvaluation (separationEquiv ((⨂ₜ v, x v) ⊗ₜ q k)) M`.
   Combining the steps gives the stated identity.

## Provenance

The module is derived; it states no external theorem. C. Mœglin and J.-L. Waldspurger, *Le
spectre résiduel de GL(n)*, Ann. Sci. École Norm. Sup. (4) 22 (1989), 605–674, normalize global
intertwining operators by products of local factors in §II.1 (pp. 643–644), and in the paragraph
immediately before Lemma III.1 (p. 650) they fix a finite set of places outside which the data
are unramified and the sections invariant, and describe the operator through the finite product
of the local operators at the remaining places. The pointwise expansion proved here is an input
to that product description: it writes the restriction of a cuspidal-pair section to the local
groups at finitely many finite places as a finite sum of multilinear functionals of local source
sections, on which the local intertwining integrals act place by place. The Lean proof does not
assume that the section is factorizable: it derives the finite expansion from the covariance and
right invariance of the separated slice and the finiteness of the double coset spaces
`P_v \ GL_N(F_v) / J_v`.

The local sections are those of F. Shahidi, *Fourier transforms of intertwining operators and
Plancherel measures for GL(n)*, Amer. J. Math. 106 (1984), 67–111, on which the intertwining
integrals (0.1), p. 72, act. `PadicSourceSpace` is the Library's smooth normalized model of
Shahidi's source: smooth rather than `K`-finite functions, with the half modulus of the
parabolic and the determinant twists `|det|^{s/2}` and `|det|^{-s/2}` on the two blocks, so that
the exponents are `(s + n)/2` and `-(s + m)/2`, with `m = r + 1` and `n = t + 1`. Shahidi's printed display on pp. 67 and 72 reads
literally as `s/2 + n/4` and `-(s/2 + m/4)`; the normalized reading is the one supported by the
computation in his Lemma 2.2, p. 84. The comparison is recorded in the Markdown page of
`Langlands.Representation.Shahidi.Induction` (section "The induction-exponent display").
