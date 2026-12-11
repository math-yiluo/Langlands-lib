# Reducing the proper pullback comparison to pushforward cohomology

`CanonicalCohomologyPullbackComparisonStatement` (module
`Langlands.Geometry.LambdaAdicCohomologyTraceReduction`) asks that realization data `D` with
canonical pullbacks have a `CohomologyPullbackComparison P D`. That is a family of natural
isomorphisms `etaleCohomology P X i ≅ D.realize X ⋙ proEtaleCohomology ℓ X i` on proper
`Ω`-schemes `X`, compatible with pullback along proper morphisms (`CohomologyPullbackCompatible`).
This module puts a third cohomology between the two sides: the cohomology of the derived
pushforward to the point. It splits the statement into two comparisons with it.

- `ProperPushforwardComparisonStatement` concerns only the six operations of the
  `weil-conjectures` package. On a proper scheme, compactly supported cohomology is the
  cohomology of the derived pushforward, `Ra_! ≅ Ra_*`, and this identification is compatible
  with proper pullback.
- `ProperLambdaAdicComparisonStatement` is the λ-adic comparison. On a proper scheme, the λ-adic
  étale cohomology `(lim_n Hⁱ(X, F_n)) ⊗ ℚ̄_ℓ` of a lisse system is the cohomology of the derived
  pushforward of its ambient realization `ℚ̄_ℓ ⊗ᴸ lim_n F_n`. This is compatible with étale
  pullback and the canonical pullback comparison `ambientPullbackMap`.

For λ-adic cohomology see Deligne, *Rapport sur la formule des traces*, SGA 4½, 2.9–2.11. For
the pro-étale side see Bhatt–Scholze, *The pro-étale topology for schemes*: §6.5 treats
constructible complexes as complete objects with constructible reductions, and §6.8 (Lemma
6.8.2) treats `ℚ̄_ℓ`-coefficients as a colimit over finite extensions. This module states the
two comparisons and proves that together they give the target statement. It does not prove
either comparison.

## Pushforward cohomology and its pullback

Let `Λ = Profinite.padicAlgClRingObj ℓ`. Let `a_X = (toPoint X.base).left` be the structure
morphism of `X : SeparatedFiniteType Ω`.

- `pushforwardCohomology ℓ X i` is the functor `R(a_X)_* ⋙ gradedHom ℓ Ω (-i)` on the derived
  category of `ℚ̄_ℓ`-module objects (`rationalRing ℓ X`) on the pro-étale site of `X`. Its value
  at `K` is `Hⁱ(X, K) = Hom(𝟙[-i], Ra_{X,*} K)`. It uses the same derived category
  (`HasDerivedCategory.ofIsGrothendieckAbelian`) as `LambdaAdicRealization`.
- `left_comp_toPoint_left g`: for `g : Y.base ⟶ X.base`, `g.left ≫ a_X = a_Y`. This is the
  package lemma `comp_toPoint` applied to the underlying morphisms.
- `derivedPushforwardPullback g a`, for `a : Lg^* K ⟶ K'`, is a map
  `Ra_{X,*} K ⟶ Ra_{Y,*} K'`. It is the composite of the following maps:
  - `Ra_{X,*}` applied to the unit `K ⟶ Rg_* Lg^* K` of `derivedUpperStarLowerStarAdjunction`;
  - `Ra_{X,*}` applied to `Rg_* a`;
  - the composition isomorphism `rightDerivedLowerStarComp`, which gives
    `Ra_{X,*} Rg_* ≅ R(g ≫ a_X)_*`;
  - the identification `R(g ≫ a_X)_* = Ra_{Y,*}`, as `eqToIso` along `left_comp_toPoint_left`.
- `pushforwardPullback g a i` is `gradedHom ℓ Ω (-i)` applied to it, a map
  `Hⁱ(X, K) ⟶ Hⁱ(Y, K')`.
- `pushforwardPullback_comp`: `pushforwardPullback g a i ≫ (pushforwardCohomology ℓ Y i).map b`
  is `pushforwardPullback g (a ≫ b) i`. The proof uses functoriality and the naturality of the
  two isomorphisms of functors.

## The two comparisons

- `ProperPushforwardComparison ℓ Ω` is a structure with two fields.
  - `iso X i` is a natural isomorphism
    `proEtaleCohomology ℓ X i ≅ ι ⋙ pushforwardCohomology ℓ X i` on `Realized ℓ X.base.left`,
    for proper `X` and `i : ℤ`. Here `ι` is the inclusion of bounded constructible complexes.
  - `pullback` holds for proper `X`, `Y` and proper `g : Y.base ⟶ X.base`. For every `M`,
    `iso X i` followed by `pushforwardPullback g` of the identification
    `(boundedConstructibleUpperStarCompatibility Λ ℓ g).inv.app M : Lg^* (ι M) ⟶ ι (g^* M)`
    equals `pointGrade ℓ Ω i` of `proEtalePullback ℓ g M` followed by `iso Y i`.
- `ProperPushforwardComparisonStatement`: for a finite field `k`, an algebraic closure `Ω` of
  `k` and a prime `ℓ ≠ char k`, `ProperPushforwardComparison ℓ Ω` is nonempty.
- `ProperLambdaAdicComparison P Ω hL`, for `hL : PreservesLisse 𝒪`, is a structure with two
  fields.
  - `iso X i` is a natural isomorphism
    `etaleCohomology P X.base.left i ≅ ι ⋙ ambientRealization P X.base.left ⋙
    pushforwardCohomology ℓ X i` on lisse systems, for proper `X` and `i : ℕ`.
  - `pullback` holds for proper `X`, `Y` and proper `g`, for the standard derived categories
    of étale module sheaves and of `𝒪`-modules. Take `S` on `X`, `T` on `Y` and a map
    `b : g^* S ⟶ T` of lisse systems. The étale square starts from `etaleCohomology` of `S`. It
    applies the étale pullback `cohomologyPullback g.left 𝒪 i`, then `b`, then `iso Y i`. This
    equals `iso X i` followed by `pushforwardPullback g` of
    `(ambientPullbackMap P g.left).app S.obj ≫ (ambientRealization P Y.base.left).map b.hom`.
    The left-hand side has the same form as in `CohomologyPullbackCompatible`.
- `ProperLambdaAdicComparisonStatement` has the setting of
  `CanonicalCohomologyPullbackComparisonStatement`. Its conclusion is that for every
  `hL : PreservesLisse 𝒪` with `LevelUnitsIso P Ω`, `ProperLambdaAdicComparison P Ω hL` is
  nonempty. Realization data supply both hypotheses (`D.preservesLisse` and `D.finiteLevel`).

## The reduction

- `cohomologyIsoOfPushforward c D e X i` is the composite of `e.iso X i` with the inverse of
  `c.iso X i`, whiskered by `D.realize X`. Its type is
  `etaleCohomology P X.base.left i ≅ D.realize X ⋙ proEtaleCohomology ℓ X i`. The realization
  `D.realize X` followed by `ι` is `ι ⋙ ambientRealization P X.base.left` by definition.
- `cohomologyPullbackCompatible_of_pushforward` proves `CohomologyPullbackCompatible` for these
  isomorphisms when `D.HasCanonicalPullback` holds. Take `S`, `T` and `a : g^* S ⟶ T`, and
  write `φ = D.pullbackCoefficient g a`. By the `pullback` field of `e`, it suffices to show
  that `c.iso X i` followed by `pushforwardPullback g (ambientPullbackMap ≫ ambientRealization.map
  a.hom)` equals `pointGrade` of `proEtalePullback ℓ g M ≫ RΓ_c(φ)` followed by `c.iso Y i`.
  The steps are:
  - naturality of `c.iso Y i` at `φ`;
  - the `pullback` field of `c`;
  - `pushforwardPullback_comp`;
  - the identity `ι φ = ambientPullbackMap ≫ ambientRealization.map a.hom`. This holds because
    `D.HasCanonicalPullback` makes `D.pullbackIso g` the comparison `realizationPullbackMap`,
    whose components are those of `ambientPullbackMap`.
- `CohomologyPullbackComparison.ofPushforward` assembles the structure.
- `CohomologyPullbackReductionStatement` is the implication
  `ProperPushforwardComparisonStatement.{u} → ProperLambdaAdicComparisonStatement.{u} →
  CanonicalCohomologyPullbackComparisonStatement.{u}`. The theorem
  `cohomologyPullbackReduction` proves it.
