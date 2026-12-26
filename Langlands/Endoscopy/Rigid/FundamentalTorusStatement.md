# Statements: fundamental maximal tori and surjectivity on first cohomology

Sources:

- R. E. Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986),
  365–399 (source id `kottwitz-1986-elliptic-singular-terms`), §10, Lemma 10.2 (printed
  pp. 397–398): for a fundamental maximal torus `T` of a connected reductive group `G` over a
  `p`-adic or real field `F`, the map `H¹(F, T) → H¹(F, G)` is surjective.
- T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016) (source id
  `kaletha-rigid-inner-forms-2016`), Proposition 3.6, Corollary 3.7(2) and §4.2, Step 3:
  for a fundamental maximal torus `S` of `G` and `[Z → G] ∈ 𝓡` (so `Z ⊂ S`), the map
  `H¹(u → W, Z → S) → H¹(u → W, Z → G)` is surjective, proved by the four-lemma from Lemma 10.2
  for `S̄ = S/Z ⊂ Ḡ = G/Z` and the surjection `H¹(u → W, Z → S) → H¹(Γ, S̄)` of Proposition 3.6;
  this surjectivity gives the uniqueness of Step 3.

This file states the results and does not prove them. It does not define fundamental maximal
tori: each statement asserts the existence of a maximal torus with the stated property, which
is how the results are used. The objects `[Z → G]` of `𝓡` and `[Z_S → S]` of `𝒯` are
`ReductiveObject` and `TorusObject` with their validity conditions `ReductiveObject.IsValid` and
`TorusObject.IsValid` (`Langlands.Endoscopy.Rigid.Abelianized`,
`Langlands.Endoscopy.Rigid.TateNakayama`).

- `FundamentalTorusH1SurjectiveStatement` (Lemma 10.2 for `Ḡ`): let `F` be a nonarchimedean
  local field of characteristic `0` (for some valuation and topology on `F`), or `F ≅ ℝ`, or
  `F ≅ ℂ`, with separable closure `K`. For every valid `X : ReductiveObject F` there are a valid
  `T : TorusObject F`, a maximal torus `f : S → G` (`GroupScheme.IsMaximalTorus`), a map
  `f̄ : S̄ → Ḡ` with `q_S ≫ f̄ = f ≫ q`, and an isomorphism `g : Z_S → Z` with
  `z_S ≫ f = g ≫ z`, such that `f̄` on `K`-points induces a surjection
  `LocalDuality.mapContinuousH1` from `H¹(Γ, S̄(K))` to `H¹(Γ, Ḡ(K))` on classes with a locally
  constant representative. For a fundamental maximal torus `S` of `G` one takes `Z_S = Z`,
  `S̄ = S/Z`; then `S̄` is a fundamental maximal torus of `Ḡ` and Lemma 10.2 applies. Over `ℂ`
  both cohomology sets are trivial.
- `FundamentalTorusRigidSurjectiveStatement` (Corollary 3.7(2)): for `F` with a local invariant
  (`IsLocalInvariant`), the canonical extension `W` (`UExtension.IsCanonical`) and every valid
  `X : ReductiveObject F` there are data `T, f, f̄, g, hz` as above such that
  `schemeMap W T.z X.z f g hz : H¹(u → W, Z_S → S) → H¹(u → W, Z → G)` is surjective.
- `FundamentalTorusRigidReductionStatement`: the first statement implies the second. This is
  Kaletha's four-lemma argument: a class of `H¹(u → W, Z → G)` maps to `H¹(Γ, Ḡ)`; Lemma 10.2
  lifts the image to `H¹(Γ, S̄)` and Proposition 3.6 (`QuotientMapStatement`) lifts it further
  to `H¹(u → W, Z_S → S)`; two classes of `H¹(u → W, Z → G)` with the same image in `H¹(Γ, Ḡ)`
  differ, after conjugation, by a cocycle with values in the central subgroup `Z`, which comes
  from `Z_S` through `g`.
- `ReductiveIsomorphismUniquenessReductionStatement`: the second statement implies
  `ReductiveIsomorphismUniquenessStatement` (`Langlands.Endoscopy.Rigid.AbelianizedStatement`).
  Every element of `Ȳ_{+,tor}(Z → G)` is sent by a family with the properties of
  `IsKalethaReductiveFamily` to a class of `H¹_ab(u → W, Z → G)`, which comes from a class of
  `H¹(u → W, Z_S → S)`; by the extension property both families send the image in
  `Ȳ_{+,tor}(Z → G)` of the corresponding element of `Ȳ_{+,tor}(Z_S → S)` to that class, and
  injectivity of the first family identifies the two images.
