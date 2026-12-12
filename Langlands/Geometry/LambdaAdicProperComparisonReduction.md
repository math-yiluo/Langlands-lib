# Reducing the proper λ-adic comparison to a rational and an integral comparison

`ProperLambdaAdicComparisonStatement` (module
`Langlands.Geometry.LambdaAdicCohomologyPullbackReduction`) asks for a
`ProperLambdaAdicComparison P Ω hL`. For a proper `Ω`-scheme `X` and a lisse system
`(F_n)` of `𝒪`-module sheaves, this compares the λ-adic étale cohomology
`(lim_n Hⁱ(X, F_n)) ⊗ ℚ̄_ℓ` with `Hⁱ(X, ℚ̄_ℓ ⊗ᴸ lim_n F_n)`, the cohomology of the derived
pushforward to the point of the ambient realization. The comparison has to be compatible with
proper pullback.

This module puts a third cohomology between the two sides. It is the integral cohomology
`Hⁱ(X, N) = Γ(s, Hⁱ(Ra_{X,*} N))` of the integral limit `N = lim_n F_n`, which is a module
over the integral stage `𝒪_E` of the coefficient presentation. The module splits the λ-adic
comparison into two steps.

- **Rational step.** Extending scalars from `𝒪_E` to `ℚ̄_ℓ` commutes with derived pushforward
  to the point and with taking cohomology:
  `ℚ̄_ℓ ⊗_{𝒪_E} Hⁱ(X, N) ≅ Hⁱ(X, ℚ̄_ℓ ⊗ᴸ N)`.
- **Integral step.** On a proper scheme, the inverse limit of the étale cohomology of the
  levels is the integral cohomology of the derived pushforward of the limit:
  `lim_n Hⁱ(X, F_n) ≅ Hⁱ(X, lim_n F_n)`.

Both steps are the λ-adic formalism of Deligne, *Rapport sur la formule des traces*, SGA 4½,
2.9–2.11, transported to the pro-étale site of Bhatt–Scholze, *The pro-étale topology for
schemes*. There, on the replete pro-étale topos, `lim F_n ≃ R lim F_n` for a tower with
surjective transition maps (Proposition 3.1.10, p. 17), and the pro-étale cohomology of a
pulled-back étale sheaf is its étale cohomology (Corollary 5.1.6, p. 35). Lemma 6.8.2
(pp. 58–59) treats `ℚ̄_ℓ`-coefficients as a colimit over finite extensions of `ℚ_ℓ`.

The module states the two steps as structures and as statements. It proves that together they
give `ProperLambdaAdicComparisonStatement`. It does not prove either step.

## Integral cohomology of the derived pushforward

Let `Λ₀ = Profinite.integersRingObj ℓ P.stage` be the condensed ring of the integral stage, and
let `a_X = (toPoint X.base).left` for `X : SeparatedFiniteType Ω`.

- `derivedPushforwardPullbackOver Λ g a` is the pullback map `Ra_{X,*} K ⟶ Ra_{Y,*} K'` along
  `g : Y.base ⟶ X.base`, induced by `a : Lg^* K ⟶ K'`. Here `Λ` is any commutative condensed
  ring. The map is the composite of four maps:
  - `Ra_{X,*}` applied to the unit `K ⟶ Rg_* Lg^* K` of `derivedUpperStarLowerStarAdjunction`;
  - `Ra_{X,*}` applied to `Rg_* a`;
  - the composition isomorphism `rightDerivedLowerStarComp`;
  - the identification `R(g ≫ a_X)_* = Ra_{Y,*}` along `left_comp_toPoint_left`.

  For `Λ = Profinite.padicAlgClRingObj ℓ` this is `derivedPushforwardPullback g a`.
- `integralPushforwardCohomology P X i` is the functor
  `R(a_X)_* ⋙ homologyFunctor i ⋙ pointSectionsIntegral ℓ Ω P.stage`. It goes from the
  derived category of `Λ₀`-module objects (`integralRing P X.base.left`) to modules over the
  integral stage.
- `integralPushforwardPullback P g a i` applies `homologyFunctor i ⋙ pointSectionsIntegral` to
  `derivedPushforwardPullbackOver Λ₀ g a`. It is a map `Hⁱ(X, K) ⟶ Hⁱ(Y, K')`.

## The integral part of the ambient pullback

- `integralAmbientPullback P f S` is a map `Lf^* (lim S) ⟶ lim (f^* ∘ S)` of complexes
  concentrated in degree zero. Here `S` is an inverse system of `𝒪`-module sheaves on `X` and
  `lim` is `integralLimit`. The map is the composite of three maps:
  - `singleUpperStarIso`: the derived pullback of an object in degree zero is its pullback;
  - `limit.post`: the pullback of a limit maps to the limit of the pullbacks;
  - the levelwise isomorphism `integralLevelUpperStarIso`.
- `ambientPullbackMap_app` writes `(ambientPullbackMap P f).app S` as the inverse of
  `derivedUpperStarExtendScalarsIso P.condensedMap f`, followed by the derived scalar extension
  `ℚ̄_ℓ ⊗ᴸ -` of `integralAmbientPullback P f S`.

## The two steps

- `rationalPullbackMap P g c` turns an integral map `c : Lg^* N ⟶ N'` between objects in
  degree zero into a rational one `Lg^* (ℚ̄_ℓ ⊗ᴸ N) ⟶ ℚ̄_ℓ ⊗ᴸ N'`. It first commutes the
  pullback with the scalar extension by `derivedUpperStarExtendScalarsIso`, then extends the
  scalars of `c`.
- `RationalPushforwardComparison P Ω` is a structure with two fields.
  - `iso X i` is a natural isomorphism, over module objects `N` over `integralRing P X.base.left`
    in degree zero and for every `i : ℤ`:
    `stageExtend P (Hⁱ(X, N)) ≅ pushforwardCohomology ℓ X i (ℚ̄_ℓ ⊗ᴸ N)`.
  - `pullback` asks that `iso` turn `integralPushforwardPullback P g c i` into
    `pushforwardPullback g (rationalPullbackMap P g c) i`. This holds for every
    `g : Y.base ⟶ X.base`, with no properness assumed.
- `IntegralPushforwardComparison P Ω hL` is a structure with two fields, on proper `X` and for
  `i : ℕ`.
  - `iso X i` is a natural isomorphism, over lisse systems `S`:
    `stageLift P (lim_n Hⁱ(X, S_n)) ≅ Hⁱ(X, integralLimit P X S)`.
  - `pullback` asks for compatibility with proper `g` and with a map
    `b : systemPullback g S ⟶ T` of lisse systems. On the étale side the map is the limit of
    `cohomologyPullback` followed by `b`, for the standard derived categories, as in
    `ProperLambdaAdicComparison`. On the other side it is `integralPushforwardPullback P g` of
    `integralAmbientPullback P g S` followed by `integralLimit` of `b`.

## The reduction

- `properComparisonIso R I X i` composes three isomorphisms:
  - the inverse of `limStageBaseChangeIso P`, which identifies `extendedLambdaModules P` with
    `lim ⋙ stageLift P ⋙ stageExtend P`;
  - `stageExtend P` applied to `I.iso X i`;
  - `R.iso X i` at the integral limit.

  `properComparisonIso_hom_app` gives its components; the proof is `rfl`.
- `properLambdaAdicComparison_of_pushforwardComparisons R I` proves that `properComparisonIso`
  is the `iso` field of a `ProperLambdaAdicComparison P Ω hL`. The `pullback` field combines
  four facts:
  - the naturality of `limStageBaseChangeIso`;
  - `I.pullback`, mapped by `stageExtend P`;
  - `R.pullback` at `c = integralAmbientPullback P g S ≫ integralLimit(b)`;
  - the identity `ambientPullbackMap P g S ≫ ambientRealization(b) = rationalPullbackMap P g c`,
    which follows from `ambientPullbackMap_app`.

## The statements

- `RationalPushforwardComparisonStatement` asks for a `RationalPushforwardComparison P Ω` for
  every separably closed field `Ω` of prime characteristic `p ≠ ℓ` and every coefficient
  presentation `P`. No assumption on `𝒪` beyond `CommRing` is made.
- `IntegralPushforwardComparisonStatement` asks for an `IntegralPushforwardComparison P Ω hL`
  in the setting of `ProperLambdaAdicComparisonStatement`, with the same binders and
  hypotheses (including `LevelUnitsIso P Ω`).
- `ProperLambdaAdicComparisonReductionStatement` is the implication
  `RationalPushforwardComparisonStatement → IntegralPushforwardComparisonStatement →
  ProperLambdaAdicComparisonStatement`, in one universe `u`.
- `properLambdaAdicComparisonReduction` proves it. It fixes the data of
  `ProperLambdaAdicComparisonStatement`, obtains the two comparisons from the premises and
  applies `properLambdaAdicComparison_of_pushforwardComparisons`. An algebraic closure of a
  finite field is algebraically closed (`IsAlgClosure.isAlgClosed`), hence separably closed, so
  the rational premise applies to it.

## Conventions

The module uses the target module's derived category instance
`cohomologyPullbackReductionDerived` as a local instance, so that its derived categories are
the ones in `ProperLambdaAdicComparison`.
