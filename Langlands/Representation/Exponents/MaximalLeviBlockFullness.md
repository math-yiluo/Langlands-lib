# Fullness of induction on a non-self-associate supercuspidal block

Module
`Langlands.Representation.Exponents.MaximalLeviBlockFullness`, namespace
`Langlands.Aubert.General.RepresentedParabolic`.

## Provenance

The source is Renard, *Représentations des groupes réductifs p-adiques* (2026), VII.1.3,
Corollary (iii), printed p.226 / PDF p.232, proof on printed pp.226–227 / PDF pp.232–233.
That part says that `r_D : M(G)_Ω → M(M)_D` is an equivalence with inverse `i_P`, for the
block `M(M)_D` of a supercuspidal `ρ` of a maximal Levi `M` with `w·D ≠ D`. In particular
`i_P` is full on `M(M)_D`. Renard proves the equivalence from the adjunction between `r_D`
and `i_P` on the blocks, by showing that its two adjunction morphisms are isomorphisms. For
the morphism `r_D i_P τ → τ` he cites the geometric lemma VI.5.3.

This module proves fullness by a different, internal route, which avoids the splitting functor
`r_D`. It uses the natural filtration of `r_P ∘ i_P` from the published
`representedGeometricLemma` for `(P, P)` (Renard VI.5.1), the Frobenius counit of
`MaximalLeviBlockCounit`, and the vanishing lemma of `MaximalLeviBlockTwists`. The main results
are conditional on two hypotheses (see "Main results"):

- `hw`, the exclusion hypothesis of the target, stated verbatim;
- `hsc`, every object of the twist block is supercuspidal.

The results of this module do not use maximality of `P`, and `ρ` is an arbitrary smooth
representation of `M(F)`. `hsc` is not assumed by Renard as such. He uses it implicitly,
when he applies VI.5.3, stated for a supercuspidal representation of `M`, to objects of
`M(M)_D`. In the formal setting it follows from VI.5.2 via the lemmas
`isSupercuspidal_of_forall_irreducible_isSubquotient` and
`properJacquet_subsingleton_of_unramifiedTwist_linearEquiv` (module
`MaximalLeviBlockInduction`); the combined statement, in exactly the form of `hsc`, is
`inTwistBlock_properJacquet_subsingleton` (module `MaximalLeviBlockCuspidality`). All results
below are proved, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Closure properties of the block (section `Closure`, any topological group `Γ`)

- `InTwistBlock.of_isSubquotient`: the twist block is closed under subquotients.
- `InTwistBlock.of_exact i q hex hA hC`: if `A → B → C` is exact at `B`
  (`range i = ker q`) and `A`, `C` are in the block, then so is `B`. This uses the published
  `smooth_isSubquotient_or_of_exact`: an irreducible subquotient of `B` is one of `A` or of `C`.
- `blockQuotientLift S f h`, `blockQuotientLift_mkQ`: an intertwiner vanishing on a
  subrepresentation `S` descends to `SmoothRep.quotient A S`.

## The abstract argument (section `Beta`)

Fix a represented parabolic `P = MN` of `G` and a finite filtration `s` of the functor
`r_P ∘ i_P` (`leviJacquetInductionFunctor` for `(P, P)`) with graded pieces `s.graded j`. Fix
also an index `t`, and a class `C` of representations of `M(F)` closed under subquotients
(`hC`). Assume that every map from a graded piece `j ≠ t` at an object of `C` to an object of
`C` vanishes (`hvan`).

- `leviCounitRep hG X`: the counit `ε_X` as a map of `Rep`s out of `(r_P ∘ i_P) X`.
- `kills_of_mem`: for `X, W` in `C`, every map `(r_P ∘ i_P) X → W` kills step `t`
  (`kills_of_graded_below`).
- `blockBeta X hX : (s.graded t).obj X ⟶ X`: the map `β_X` induced by `ε_X` on the piece `t`
  (`descendGraded`). `blockBeta_projection` is its formula, and `blockBeta_naturality` says
  `β_Y ∘ (s.graded t).map f = f ∘ β_X`, from `leviCounit_naturality`.
- `blockBeta_surjective`: let `R` be the image of `β_X`. The composite of `ε_X` with
  `X → X / R` kills step `t + 1`. It also maps the higher pieces to `X / R`, which is in `C`,
  so it is zero by `eq_zero_of_kills_of_graded_above`. Since `ε_X` is surjective
  (`leviCounit_surjective`), `R = X`.
- `eq_zero_of_forall_graded`: if every map from the piece `t` at `X` to `X'` vanishes, then
  every map `(r_P ∘ i_P) X → X'` is zero.

Now assume in addition that the piece `t` is naturally isomorphic (`θ`) to the piece functor of
an intersection datum `Dt` at `P zt P` with `P' = M` (`[IsIso Dt.p']`). Let `T_X` be the
published `Dt.selfPieceEquiv X` from that piece to `X`, and `α` the automorphism of `M(F)` given
by `Dt.selfConjugation`.

- `blockGamma X hX = β_X ∘ θ⁻¹ ∘ T_X⁻¹ : X →ₗ X`. Facts proved about it:
  - `blockBeta_eq_blockGamma`: `β_X = γ_X ∘ T_X ∘ θ`.
  - `blockGamma_twisted`: `γ_X (X (α m) y) = X m (γ_X y)`.
  - `blockGamma_naturality`: `γ_Y ∘ f = f ∘ γ_X`. This uses
    `selfPieceEquiv_naturality` (module `SelfIntersectionPieceNaturality`), the naturality
    of `θ`, and `blockBeta_naturality`.
- `blockGamma_surjective`: follows from `blockBeta_surjective`.
- `blockGamma_injective`: the kernel `K` of `γ_X` is a subrepresentation of `X`, because `γ_X`
  is twisted by the bijection `α`. So `K` is in `C`. By naturality along the inclusion
  `K → X`, `γ_K` is zero. But `γ_K` is surjective, so `K = 0`.
- `blockBeta_bijective`: `β_X` is bijective.
- `blockCounit_factor`: for `X, X'` in `C`, every `h : r_P i_P X ⟶ X'` equals `ε_X ≫ g`
  for some `g : X ⟶ X'`. Proof: `h` kills step `t`, so it descends to `h_t` on the piece
  `t`. Put `g = h_t ∘ β_X⁻¹`. Then `h - ε_X ≫ g` kills step `t + 1` and maps the higher pieces
  into `C`, so it is zero.

## Main results (section `Main`)

Variables: `hG : IsConnectedReductive G`; the represented parabolic data
`p l r hp hl hr hmul`; `ρ`, a smooth representation of `M(F)`
(`SmoothRep.{0, u, max u v} ℂ (rationalPoints M)`, with `M(F)` topologized by
`leviPointTopology l hl`). Two hypotheses:

- `hw`: no `g ∈ G(F)` with `g ∉ M(F)` and automorphism `φ` of `M` with
  `φ ≫ l ≫ p = l ≫ p ≫ Ad(g)` admit an unramified `ψ` and a linear automorphism `T` of `ρ`
  with `T (ρ m x) = ψ(φ m) • ρ (φ m) (T x)`. This is the hypothesis of
  `MaximalLeviBlockStatements`, verbatim.
- `hsc`: for every `X` in `InTwistBlock Ξ ρ` (with `Ξ` the unramified characters of `M(F)`),
  the Jacquet module of `X` along every proper parabolic `p'` of `M` (`¬ IsIso p'`) is a
  subsingleton.

The block `InTwistBlock Ξ ρ` is, by definition, the target's `InBlockM`.

- `leviCounit_factor_of_inTwistBlock … ρ hw hsc hX hX' h`: for `X`, `X'` in the block, every
  `h : r_P i_P X ⟶ X'` has the form `leviCounit X ≫ g`. Proof:
  `representedGeometricLemma` for `(P, P)` gives double coset representatives `z`, data `D`, a
  bijection `e` and a filtration `s` whose piece `j` is naturally isomorphic to
  `(D (e j)).pieceFunctor`. Let `t` be the index of the identity double coset
  (`identityDoubleCosetIndex`). For `j ≠ t`, the representative is not in `M(F)`
  (`not_mem_pointImage_levi_of_ne_identityDoubleCosetIndex`). So
  `pieceFunctor_hom_eq_zero_of_inTwistBlock` and `graded_hom_eq_zero_of_iso` give `hvan`.
  There are two cases.
  - If `(D (e t)).p'` is an isomorphism, `blockCounit_factor` applies.
  - Otherwise the piece `t` at `X` is zero, because the Jacquet module of `X` along the proper
    parabolic `(D (e t)).p'` vanishes (`hsc`, `subsingleton_pieceFunctor_obj`). Then
    `eq_zero_of_forall_graded` gives `h = 0`, and `g = 0` works.
- `leviInduction_full_of_inTwistBlock … ρ hw hsc`: the functor
  `ObjectProperty.ι (InTwistBlock Ξ ρ) ⋙ leviInductionFunctor …` is full. This is fullness in
  VII.1.3, Corollary (iii). Proof: `leviInduction_full_of_factor` (module
  `MaximalLeviBlockCounit`) with the previous result.
- `leviCounit_kernel_hom_eq_zero … ρ hw hsc hX hX' g x`: for `X`, `X'` in the block, every map
  `g : SmoothRep.kernel (leviCounit X) ⟶ X'` vanishes, i.e. `g x = 0` for all `x`. Proof: let
  `N` be the image of `ker g` in `F = r_P i_P X`, and `Q = F / N`. Then `Q` is an extension of
  `X` (via the map induced by `ε_X`) by `A = ker ε_X / ker g`. `A` embeds in `X'` through `g`,
  so it is in the block, and hence so is `Q` (`InTwistBlock.of_exact`). By the factorization
  result, the projection `F → Q` factors through `ε_X`, so it kills `ker ε_X`. Hence
  `ker ε_X ⊆ N`, so every `x` in `ker ε_X` lies in `ker g`.
- `leviCounit_blockInput … ρ hw hsc`: for `X` in the block, every
  `ε : r_P i_P X ⟶ X` with `ε (mk f) = f(1)` is surjective, and every map from
  `SmoothRep.kernel ε` to an object of the block vanishes. Proof: `ε = leviCounit X` by
  `leviCounit_eq_of_mk`; then use `leviCounit_surjective` and the previous result.

## Use in the target

`leviInduction_full_of_inTwistBlock` is the fullness conjunct of part (iii) of
`MaximalLeviBlockStatements`. `leviCounit_blockInput` is the counit hypothesis `hε` of
`leviInduction_essSurj_of_blockInputs` (module `MaximalLeviBlockEssSurj`) and of
`maximalLeviBlock_essSurj` (module `MaximalLeviBlockAssembly`). The block predicate
`InTwistBlock Ξ ρ`, with `Ξ` the unramified characters of `M(F)`, unfolds to the target's
`InBlockM`.
