# Extension by zero, pullback and the projection formula

The module `Langlands.AlgebraicGeometry.ProEtaleZeroExtensionProjection` collects isomorphisms
between derived extensions by zero, derived pullbacks and derived tensor products of complexes
of module objects over the pro-étale coefficient ring `condensedRingObj Λ X` of
weil-conjectures, for a commutative ring object `Λ` of condensed abelian groups. The main one
writes the extension by zero of a tensor product `T ⊗ Lp^* M` as a tensor product of an
extension by zero of `T` with a pullback of an extension by zero of `M`. This applies when the
open immersions along which one extends fit into a commutative square with `p`.

Notation: for an open immersion `j`, `D(j_!)` is the levelwise extension by zero
`D((j)_!open⟦Λ⟧)` of complexes of module objects. For a morphism `f`, `Lf^*` is the derived
pullback `L((f)^*⟦Λ⟧)`. `⊗` is the derived tensor product of the derived category of module
objects.

## Definitions

All are isomorphisms in the derived category, in the namespace `Langlands.ProEtale`.

| Declaration | Isomorphism | Hypotheses |
| --- | --- | --- |
| `openImmersionUnitIso Λ a M` | `M ≅ La^*(D(a_!) M)` | `a : U → Z` an open immersion |
| `openImmersionProjectionIso Λ j M N` | `D(j_!)(M ⊗ Lj^* N) ≅ D(j_!) M ⊗ N` | `j : U → X` an open immersion |
| `leftDerivedUpperStarLowerShriekIsoOfEq Λ h M` | `Lg^*(D(a_!) M) ≅ Lr^* M` | `a : U → Z` an open immersion, `h : r ≫ a = g` |
| `openImmersionLowerShriekTensorIso Λ h T M` | `D(j_!)(T ⊗ Lp^* M) ≅ D(j_!) T ⊗ Lq^*(D(a_!) M)` | `j : W → Y`, `a : U → Z` open immersions, `h : j ≫ q = p ≫ a` |
| `openImmersionLowerShriekTwoTensorIso Λ h T M` | `D(j₂_!)(D(j₁_!)(T ⊗ Lp^* M)) ≅ D(j₂_!)(D(j₁_!) T) ⊗ Lq^*(D(a_!) M)` | `j₁ : W → V`, `j₂ : V → Y`, `a : U → Z` open immersions, `h : j₁ ≫ j₂ ≫ q = p ≫ a` |
| `openImmersionLowerShriekCompIsoOfEq Λ h` | `D(j₁_!) ⋙ D(j₂_!) ≅ D(J_!) ⋙ D(c_!)` | `j₁`, `j₂`, `J` and `c` open immersions with `h : j₁ ≫ j₂ = J ≫ c` |
| `leftDerivedUpperStarOpenImmersionLowerShriekTwoIso Λ h T` | `Lc^*(D(j₂_!)(D(j₁_!) T)) ≅ D(J_!) T` | the same pair of factorizations |

## Constructions

- `openImmersionUnitIso` is the unit of the adjunction `D(a_!) ⊣ La^*`
  (`ProEtale.CondensedRing.derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction'`).
  The instance
  `ProEtale.CondensedRing.isIso_derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction_unit`
  says this unit is an isomorphism, because extension by zero along an open immersion is fully
  faithful.
- `openImmersionProjectionIso` is the projection map
  `ProEtale.CondensedRing.openImmersionProjectionComparison'`, made an isomorphism by the
  instance `ProEtale.CondensedRing.isIso_openImmersionProjectionComparison'_app_app` (the derived
  projection formula for the extension by zero). Both declarations are in the weil-conjectures
  module `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenImmersionProjection`.
- `leftDerivedUpperStarLowerShriekIsoOfEq` composes the comparison
  `Lg^* ≅ Lr^* ∘ La^*` coming from `g = r ≫ a`
  (`ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq`) with `Lr^*` of the inverse of the
  unit isomorphism.
- `openImmersionLowerShriekTensorIso` first replaces `Lp^* M` by `Lj^*(Lq^*(D(a_!) M))` inside
  `D(j_!)(T ⊗ -)`. This uses the previous isomorphism for `p ≫ a = j ≫ q` and the composition
  isomorphism `L(j ≫ q)^* ≅ Lq^* ⋙ Lj^*`
  (`ProEtale.CondensedRing.leftDerivedUpperStarComp`). The projection formula along `j` then
  finishes the construction.
- `openImmersionLowerShriekTwoTensorIso` applies `D(j₂_!)` to the previous isomorphism for the
  square `j₁ ≫ (j₂ ≫ q) = p ≫ a`. It then rewrites `L(j₂ ≫ q)^*` as `Lj₂^* ∘ Lq^*` and applies
  the projection formula along `j₂`.
- `openImmersionLowerShriekCompIsoOfEq` identifies both compositions as left adjoints to
  the derived pullback along the common composite of open immersions. Applying `Lc^*` and
  the inverse unit isomorphism for `c` then gives `leftDerivedUpperStarOpenImmersionLowerShriekTwoIso`.

## Use

In the Fourier transform the kernel on a chart is an extension by zero, along two open
immersions, of a tensor product `Lp₁^* K ⊗ L_ψ` on the open part of the chart. The two-step
isomorphism splits off the factor coming from `K` as the pullback of the extension by zero of
`K` along the projection of the chart. This is the form in which the dependence of the Fourier
kernel on the coefficient complex `K` enters local computations of its nearby and vanishing
cycles.
