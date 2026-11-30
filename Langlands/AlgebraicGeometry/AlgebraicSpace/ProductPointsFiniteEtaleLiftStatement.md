# The finite étale lift in the proof of Proposition 5.2

`ProductPointsFiniteEtaleLiftStatement` states the lifting assertion in the proof of
Proposition 5.2 of Brian Conrad, *Weil and Grothendieck approaches to adelic points*
(December 31, 2011), printed pp.13–14. The registered source is
`conrad-2011-weil-grothendieck-adelic-points`, SHA-256
`fe4a9193aff4ef575665b40971f3da32f850a74d87b3f2d0fa28bba26b9cbabb`. The module only
states the result and contains no proof.

## Objects

- `C : Type u` is a commutative ring and `X : AlgebraicSpace (Spec (CommRingCat.of C))` an
  algebraic space over `Spec C`, with `IsQuasiSeparated X`: every base change of the diagonal
  of `X` to a scheme is a quasi-compact morphism of schemes
  (`Langlands/AlgebraicGeometry/AlgebraicSpace/RingPoints.lean`).
- `U : Over (Spec (CommRingCat.of C))` is a scheme over `Spec C` with `IsAffine U.left`, and
  `a : (schemeYoneda _).obj U ⟶ X.presheaf` is a map from its functor of points to `X` with
  `IsEtale a` and `IsSurjective a`: a chart of `X` that is étale and surjective
  (`Langlands/AlgebraicGeometry/AlgebraicSpace/Basic.lean`).
- `ι : Type u` is an arbitrary index type and `O : ι → Type u` a family of `C`-algebras.
  Every `O i` is a local ring and is `IsAdicComplete` for its maximal ideal.
- `RingPoints C X A` is the set of sections of `X` over the spectrum of the `C`-algebra `A`,
  and `RingPoints.changeRing φ` is the pullback along the morphism of spectra of a
  `C`-algebra map `φ`. `x i : RingPoints C X (O i)` is a point of `X` with values in `O i`.
- `ringTest C A` is `Spec A` as a scheme over `Spec C`, so `u : ringTest C A ⟶ U` is an
  `A`-valued point of `U` over `C`. The section
  `uliftYonedaEquiv ((schemeYoneda _).map u ≫ a)` of `X` over `Spec A` is its image `a(u)`.
- `Algebra.Etale R S` is Mathlib's notion of an étale algebra: formally étale and of finite
  presentation. `Basis (Fin d) R S` is a basis of `S` as an `R`-module with `d` elements.
- `∀ i, O i` and `∀ i, B i` are the product rings, with Mathlib's componentwise algebra
  structure of `∏ B i` over `∏ O i` and product `C`-algebra structures.
  `Pi.evalAlgHom C B i` is the projection to the factor `i`, and
  `IsScalarTower.toAlgHom C (O i) (B i)` is the structure map `O i → B i` as a map of
  `C`-algebras.

## The statement

`ProductPointsFiniteEtaleLiftStatement` says: for `C`, `X`, `U` and `a` as above there is a
natural number `d > 0` with the following property. For every index type `ι`, every family of
`C`-algebras `O i` that are complete local rings, and every family of points
`x i ∈ X(O i)`, there are `O i`-algebras `B i`, with `C`-algebra structures compatible with
those of the `O i`, such that

1. every `B i` is étale over `O i`;
2. every `B i` has a basis with `d` elements over `O i`;
3. `∏ B i` is étale over `∏ O i`;
4. `∏ B i` has a basis with `d` elements over `∏ O i`;
5. there is a point `u ∈ U(∏ B i)` such that, for every `i`, the image of `a(u) ∈ X(∏ B i)`
   in `X(B i)` under the projection equals the image of `x i` under `O i → B i`.

The number `d` depends only on the chart. It does not depend on `ι`, on the rings `O i` or on
the points.

## Relation to the source and derived content

In the proof of Proposition 5.2, `X_S` is a separated algebraic space of finite type over
`O_{F,S}`, the family is `O_v` for the places `v ∉ S` of a global field `F`, and Conrad
chooses "an étale cover by an affine scheme" `π : U_S → X_S`. He writes (printed pp.13–14):
"Let `N` be a uniform upper bound on such fiber degrees, and for each `v ∉ S` let
`O_v → O_v'` be an unramified extension of degree `d = N!`. Thus, the restriction
`x_v' ∈ X_S(O_v')` of `x_v` lifts to some `u_v' ∈ U_S(O_v')`. By the settled scheme case,
there is a unique `u' ∈ U_S(∏ O_v')` recovering `u_v'` for every `v ∉ S`. Let `R = ∏ O_v`
and `R' = ∏ O_v'`, so `R → R'` is a finite étale cover of degree `d`".

Items 1 and 2 are the unramified extensions of degree `d`, items 3 and 4 are the finite
étale cover `R → R'` of degree `d`, and item 5 is the point `u'` together with the property
that `π ∘ u'` recovers the restrictions `x_v'`. Since `d > 0`, the free algebras in items 2
and 4 are faithfully flat, which is the covering property.

The statement differs from Conrad's text in the following ways.

- It is stated for an arbitrary base ring `C`, an arbitrary family of complete local
  `C`-algebras and a quasi-separated algebraic space with an affine étale surjective chart.
  Conrad's case is `C = O_{F,S}` with the complete discrete valuation rings `O_v`. A
  separated space of finite type is quasi-separated and has such a chart
  (`SpaceProductPoints.isQuasiSeparated_of_isSeparated` and
  `SpaceProductPoints.exists_affine_atlas` in `SpaceProductPointsSurjective.lean`).
- The extensions `B i` are finite étale and free of rank `d`, and are not required to be
  local rings. Conrad's `O_v'` is the unramified extension of degree `d`, which is a
  discrete valuation ring; it exists because the residue field of `O_v` is finite. An
  algebraically closed field is a complete local ring with no local finite étale extension
  of degree `d > 1`, so for a general family the extensions cannot be required to be local.
- Conrad adds that `R → R'` is a `Z/(d)`-torsor, by the cyclic Galois groups of the factors.
  The statement makes no assertion about a group action.
- The uniqueness of `u'` is not asserted. It follows from the scheme case of the
  product-point comparison for the affine scheme `U`.

Derived here: the name of the statement, its generality, and the formulation of the
restriction property through `RingPoints.changeRing`.

## Not stated here

- The descent of `a(u)` to a point of `X(∏ O i)`, which finishes Conrad's proof, is not part
  of this statement. For separated `X` of finite type it is
  `SpaceProductPoints.separatedProductPoints_surjective` in
  `SpaceProductPointsSurjective.lean`.
- Proposition 5.2 itself is `Langlands.Global.AdelicSpaceLevelPointsStatement`.
