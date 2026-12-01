# The pointed local restriction of the vanishing-cycles triangle

Module `Langlands.Correspondence.Laumon.VanishingCyclesPointedRestriction`. It proves the second
part of the Library statement `Langlands.Henniart.Laumon.VanishingCyclesProperExchangeStatement`
(module `Langlands.Correspondence.Laumon.VanishingCycles`), as the theorem
`exists_pointedRestriction`.

For comparison with the classical theory, in SGA 7 XIII: the formula (2.1.2.3), p. 99,
describes the geometric nearby cycles as `ī^* Rj̄_* K_η̄`, and Proposition (2.1.4), p. 100,
computes their stalk at the geometric point `(x, η̄)` defined by a geometric point `x` of the
special fibre as the derived sections `RΓ(X_(x) ×_{S^nr} η̄, K)` on the geometric generic fibre
of the strict henselization `X_(x)` of `X` at `x`. The vanishing cycles are the third vertex of
the specialization triangle (2.1.2.4), p. 100,
`sp^* i^* K ⟶ (RΨ(K))_η ⟶ RΦ(K) ⟶ sp^* i^* K[1]`. Taking the stalk of that triangle at `x`
and inserting Proposition (2.1.4) for the middle vertex describes the stalk of `RΦ(K)` at `x` as
the cone of the specialization map on the strict localization at `x`.

The Lean result proved here is the part of that description which holds without hypotheses:
there is a morphism of triangles from the stalk at `x` of the vanishing-cycles triangle to the
triangle on the specialization map of the strict localization at `x`, whose first component is
the identification of the stalks and whose second component is the restriction of nearby cycles,
and its third component is invertible whenever that restriction is. The invertibility of the
restriction is a separate Library statement, `StrictNearbyStalkFormulaStatement` (module
`Langlands.Correspondence.Laumon.NearbyCycles`); this module does not use it.

## Setting

Let `Λ` be a commutative condensed ring, `k` a field, `f : X ⟶ Spec A` a chart with
`ι : A →+* endStrictRing k`, and `M = traitNearbyModel ι f` its trait model, with special fibre
`i`, generic inclusion `j` and `ε = j`. Let `B` be a complex on `X` with pullback
`B^nr = strictChartPullback Λ ι f B` to the strict chart, and let
`x : Spec F ⟶ strictChartSpecial ι f` be a geometric point of the strict special fibre with `F`
separably closed. Write `p` for the map of the strict localization at `x` to the strict chart,
`s` for its closed point, `a` for the inclusion of its generic fibre
(`strictLocalGenericInclusion x`) and `b` for the second projection of the pullback of `p` and
`j`, so that `sq : CommSq b a j p` is the square of generic fibres.

- `Lx^*` of the vanishing-cycles triangle of `B^nr` is the triangle
  `Lx^* Li^* B^nr ⟶ Lx^* Ψ(B^nr) ⟶ Lx^* Φ(B^nr) ⟶ Lx^* Li^* B^nr[1]`.
- `strictLocalSpecialization Λ f x B : Ls^* Lp^* B^nr ⟶ Ls^* Ra_* L(a ≫ p)^* B^nr` is `Ls^*`
  of the unit of `La^* ⊣ Ra_*` at `Lp^* B^nr`, followed by `Ls^* Ra_*` of the inverse of the
  composition isomorphism `L(a ≫ p)^* ≅ Lp^* ⋙ La^*` at `B^nr`; its codomain is
  `strictLocalNearbyGerm Λ x B`, and its chosen cone triangle is the target.
- `strictLocalStalkIso Λ f x` identifies `Lx^* Li^*` with `Ls^* Lp^*` through the composition
  isomorphisms and `s ≫ p = x ≫ i`.
- `strictNearbyStalkRestriction Λ x B : Lx^* Ψ(B^nr) ⟶ Ls^* Ra_* L(a ≫ p)^* B^nr`, with the
  same codomain `strictLocalNearbyGerm Λ x B`, where `Ψ(B^nr) = Li^* Rj_* Lε^* B^nr`. It is the
  composition isomorphisms `Lx^* Li^* ≅ L(x ≫ i)^* ≅ Ls^* Lp^*` (from `s ≫ p = x ≫ i`), then
  `Ls^*` of the base change map `Lp^* Rj_* ⟶ Ra_* Lb^*` of `sq` at `Lε^* B^nr`, then `Ls^* Ra_*`
  of the inverse of the composition isomorphism `L(a ≫ p)^* ≅ Lj^* ⋙ Lb^*` for
  `b ≫ j = a ≫ p` at `B^nr`, which takes `Lb^* Lj^* B^nr = Lb^* Lε^* B^nr` (as `ε = j`) to
  `L(a ≫ p)^* B^nr`.

## Results

- `pullbackSquareComparison_hom_app_comp_compOfEq_inv_app`: for a commutative square
  `sq : CommSq g' p' p g` of schemes, the component at `K` of the pullback comparison
  `(pullbackSquareComparison Λ sq).hom`, followed by the inverse of
  `leftDerivedUpperStarCompOfEq Λ sq.w`, is the inverse of the composition isomorphism
  `leftDerivedUpperStarComp Λ p' g`. The proof unfolds the comparison
  (`pullbackSquareComparison_hom_app`) and cancels the composition isomorphisms after a `subst`
  of the equation of the square.
- `pullbackSquareComparison_hom_app_comp_eqToHom_comp_compOfEq_inv_app`: the same with a functor
  `G` equal to `L(p)^*` and an isomorphism `d` heterogeneously equal to
  `leftDerivedUpperStarCompOfEq Λ sq.w`, in the form in which these appear after unfolding the
  definitions above.
- `chartSpecialization_comp_strictNearbyStalkRestriction`: the square
  `Lx^*(sp_{B^nr}) ≫ strictNearbyStalkRestriction Λ x B =
  (strictLocalStalkIso Λ f x B^nr).hom ≫ strictLocalSpecialization Λ f x B`.
- `mapTriangle_chartVanishingTriangle_upperStar_distinguished`: `Lx^*` of a vanishing-cycles
  triangle is distinguished, since `Lx^*` is a triangulated functor (an instance found by
  instance search).
- `exists_pointedRestriction`: there is a morphism of triangles `θ` from `Lx^*` of the
  vanishing-cycles triangle of `B^nr` to `chosenCoconeTriangle (strictLocalSpecialization Λ f x B)`
  with `θ.hom₁ = (strictLocalStalkIso Λ f x B^nr).hom` and
  `θ.hom₂ = strictNearbyStalkRestriction Λ x B`, and `θ.hom₃` is invertible when
  `strictNearbyStalkRestriction Λ x B` is. The morphism is `exists_triangle_hom_of_comm` (module
  `Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeTriangle`) applied to the square
  above; the third component is invertible by Mathlib's `isIso₃_of_isIso₁₂`, since the first
  component is an isomorphism.

## The proof of the square

Specialization on the chart is `Li^*` of the unit of `Lj^* ⊣ Rj_*` (`chartSpecialization_eq`,
module `Langlands.Correspondence.Laumon.NearbySpecializationProof`). After unfolding the
definitions, the square becomes an identity between composites of the composition isomorphisms
of derived pullbacks, the units of `Lj^* ⊣ Rj_*` and `La^* ⊣ Ra_*`, and the base change map of
`sq`, which the weil-conjectures package defines as `Adjunction.exchangeRight` of the composition
isomorphisms. The private lemma `pointedRestriction_aux` proves this identity in arbitrary
categories: by `Adjunction.exchangeRight_eq_mateEquiv` the base change map is a mate, the unit
identity of mates (`CategoryTheory.unit_mateEquiv`) rewrites the unit of `Lj^* ⊣ Rj_*` followed
by the mate as the unit of `La^* ⊣ Ra_*` followed by `Ra_*` of the square, and the remaining
isomorphisms cancel by naturality and by
`pullbackSquareComparison_hom_app_comp_eqToHom_comp_compOfEq_inv_app`.

## Lean notes

The unfolded square contains the base change map at `Lε^* B^nr`, with `ε` in place of `j` (the
two are definitionally equal) and with proofs elaborated in different modules. Unifying the
abstract lemma with the goal directly makes both the elaborator and the kernel unfold the
projection `NatTrans.app` before comparing its arguments, which times out. The variant
`pointedRestriction_aux'` therefore takes the functor `Lε`, an equation `Lε = Lj` and the unit up
to heterogeneous equality as arguments, and the local tactic `refine_pointedRestriction` reads
`Lε` and the complex from the goal and writes the component of the exchange morphism with the
private definition `natApp` (equal to `NatTrans.app` by definition, but not a projection), so that
the kernel compares the two sides argument by argument.
