# Néron models and base change of ramification index one

The module `Langlands.AbelianScheme.NeronModelRamificationIndexOneBaseChange` proves
`Langlands.AbelianScheme.NeronModelRamificationIndexOneBaseChangeStatement` by the
theorem `Langlands.AbelianScheme.neronModelRamificationIndexOneBaseChange`. Let `V → W`
be a local homomorphism of discrete valuation rings with fraction fields `K` and `L`.
Assume that the maximal ideal of `V` generates that of `W` and that the residue
extension is separable algebraic. Then for every Néron model `N` over `V` of an
abelian variety `B` over `K`, the base change `N ×_V W` satisfies
`NeronModelInfra.NeronModelPropertyBundle W L`.

The proof imports `Langlands.AlgebraicGeometry.DvrSmootheningProof` for the
existence of smoothenings over discrete valuation rings and the lifting of points
over extensions of ramification index one through the smooth locus.

## Source

Bosch, Lütkebohmert and Raynaud, *Néron Models* (literature ID
`bosch-lutkebohmert-raynaud-1990-neron-models`), §7.2, Theorem 1 (ii) and Corollary 2
(printed pp. 176–177). The proof follows the variant after Theorem 1 on printed p. 177.
For a Néron model `X` over `R` and an extension `R'` of ramification index one, let
`R''` be of ramification index one over `R'`, with fraction field `K''`. Every
`K''`-point of `X_K` extends to an `R''`-point of `X`. The source first extends the
point to an `R`-model of `X_K` of finite type, then uses smoothening (§3.6) and the
Néron mapping property of `X`. Taking for `R''` the local rings of smooth `R'`-schemes
at the generic points of their special fibres gives the weak Néron property of
`X ⊗_R R'`. For smooth separated group schemes this implies the Néron mapping
property by §4.4, Theorem 1.

In Lean the argument takes place over `V` and `W`, using the group law on the given
Néron model. The valuative criterion extends the generic point to the proper flat
model `Langlands.AbelianScheme.properDvrModel V K B`. Smoothening lifts the extended
point to an open subscheme smooth over `V`, to which the Néron mapping property applies.

## Declarations

The following declarations are in `Langlands.AbelianScheme.NeronRamificationIndexOne`.

- `algebraMap_injective_of_map_maximalIdeal R O` proves injectivity of `algebraMap R O`.
  It assumes `R` and `O` are discrete valuation
  rings with `(maximalIdeal R).map (algebraMap R O) = maximalIdeal O`.
- `pointExtension_of_smoothening hS N` takes `hS : DvrSmootheningStatement` and a Néron
  model `N : NeronModel V K B` and proves that the structure morphism `N.group.X.hom` satisfies
  `WeakNeronPointExtension.RamificationIndexOnePointExtension V`. That is, a point of `N`
  with values in the fraction field `F` of a discrete valuation ring `O` of ramification
  index one over `V`, lying over the generic point of `Spec O`, extends to a point with
  values in `O`.
- `pointExtension_baseChange_of_smoothening hS hmax hsep N` proves
  `RamificationIndexOnePointExtension W` for the structure morphism
  `((CommGroupScheme.baseChange (Spec.algebraMap V W)).obj N.group).X.hom` of `N ×_V W`
  under the hypotheses on `V → W`.
- `neronModelPropertyBundle_baseChange_of_smoothening L hS hmax hsep N` proves
  `NeronModelPropertyBundle W L` for that structure morphism under the same hypotheses,
  where `L` is a fraction field of `W`.

The namespace `Langlands.AbelianScheme` contains the following theorems.

- `neronModelRamificationIndexOneBaseChange_of_smoothening hS` derives
  `NeronModelRamificationIndexOneBaseChangeStatement.{u}` from
  `hS : DvrSmootheningStatement.{u}`.
- `neronModelRamificationIndexOneBaseChange` proves
  `NeronModelRamificationIndexOneBaseChangeStatement.{u}`.

## Proofs as implemented

`algebraMap_injective_of_map_maximalIdeal`. If the kernel is nonzero, it is a nonzero
prime ideal of a ring of dimension one, hence the maximal ideal of `R`. Then the image of
the maximal ideal of `R` is zero, so the maximal ideal of `O` is zero, which is
impossible in a discrete valuation ring (`IsDiscreteValuationRing.not_a_field`).

`pointExtension_of_smoothening`. Let `a : Spec F ⟶ N` lie over
`Spec(O → F) ≫ Spec(V → O)`, and write `n = N.group.X.hom` and
`sp : Spec K ⟶ Spec V`.

1. *Generic point.* The composite `V → O → F` is injective by the previous lemma and the
   injectivity of `O → F`. So it factors through `K` (`IsFractionRing.lift`), giving
   `γ : Spec F ⟶ Spec K` with `γ ≫ sp = a ≫ n`, and `aK = pullback.lift a γ` into the
   generic fibre of `N`.
2. *The proper model.* Let `M = properDvrModel V K B`, with
   `M.genericPullback : IsPullback M.genericInclusion B.X.hom M.toBase sp`. Let
   `e : N_K ⟶ B` be the morphism of schemes of the inverse of the generic
   identification `N.genericIso`. Then `b = aK ≫ e ≫ M.genericInclusion : Spec F ⟶ M`
   lies over `Spec(O → F) ≫ Spec(V → O)`. The valuative criterion of existence for the
   proper `M.toBase` (`UniversallyClosed.eq_valuativeCriterion`) gives
   `b' : Spec O ⟶ M` over `Spec V` with `Spec(O → F) ≫ b' = b`.
3. *Smoothening.* The morphism `M.toBase` is proper, so it is locally of finite type and
   quasi-compact. Its generic fibre is isomorphic to `B` through
   `M.genericPullback.isoPullback`, hence smooth. The hypothesis `hS` gives
   `g : X' ⟶ M` with the lifting property. Applied to `b'`, it gives an open `U ⊆ X'`
   with `U.ι ≫ g ≫ M.toBase` smooth and `a' : Spec O ⟶ U` with
   `a' ≫ U.ι ≫ g = b'`.
4. *Néron mapping property.* Let `t = U.ι ≫ g ≫ M.toBase`. Form `u` by composing the
   maps of generic fibres induced by `U.ι` and `g`, the inverse of
   `M.genericPullback.isoPullback`, and the underlying scheme morphism of
   `N.genericIso.hom`. It lies over `Spec K`. Surjectivity in
   `N.property.neronMapping` for the smooth `t` gives `ψ : U ⟶ N` over `Spec V` whose
   generic fibre is `u`. The required point is `l = a' ≫ ψ`. It lies over
   `Spec(V → O)` because `a' ≫ t = b' ≫ M.toBase`. For `Spec(O → F) ≫ l = a`, let
   `cK = pullback.lift (Spec(O → F) ≫ a') γ`, a map into the generic fibre of `U`. Then
   `Spec(O → F) ≫ l = cK ≫ u ≫ pullback.fst`, and `cK ≫ u = aK`. The latter is checked
   on the two projections of the generic fibre of `M`. On the first projection,
   `Spec(O → F) ≫ a' ≫ U.ι ≫ g = Spec(O → F) ≫ b' = b`. On the second, both sides are
   `γ`. The result follows by cancelling `isoPullback` with its inverse and using
   `N.genericIso.inv ≫ N.genericIso.hom = 𝟙`.

`pointExtension_baseChange_of_smoothening`. Let `O` be a discrete valuation ring of
ramification index one over `W`, and give it the composite `V`-algebra structure
`V → W → O`. The composite is a local homomorphism, and
`Langlands.AlgebraicGeometry.isRamificationIndexOne_of_isScalarTower` shows that it has
ramification index one. A point `a : Spec F ⟶ N ×_V W` over
`Spec(O → F) ≫ Spec(W → O)` gives `a ≫ pullback.fst : Spec F ⟶ N` over
`Spec(O → F) ≫ Spec(V → O)`. The previous theorem extends it to `l : Spec O ⟶ N` over
`Spec(V → O)`, and `pullback.lift l (Spec(W → O))` is the required extension. It is
checked on the two projections of the fibre product.

`neronModelPropertyBundle_baseChange_of_smoothening`. The structure morphism of
`N ×_V W` is `pullback.snd N.group.X.hom (Spec.algebraMap V W)` by definition. It is
smooth, separated, locally of finite type and quasi-compact by base change from the
corresponding fields of `N.property`. By the previous theorem and
`WeakNeronPointExtension.weakNeronMappingProperty_of_pointExtension`, it has the weak
Néron mapping property over `W` with respect to `L`. The group law of `N ×_V W`, the
base change of that of `N`, is a `GrpObj` structure in schemes over `Spec W`. It gives
a relative group law (`GoodReductionJacobian.relativeGroupLawOfGrpObj`), and
`WeakNeronPointExtension.neronUniqueExtension_of_weakNeronMappingProperty` gives the
Néron mapping property.

`neronModelRamificationIndexOneBaseChange_of_smoothening`. After introducing the data
of the statement, this is the previous theorem.

`neronModelRamificationIndexOneBaseChange` applies that implication to
`Langlands.AlgebraicGeometry.dvrSmootheningStatement`, supplied by
`Langlands.AlgebraicGeometry.DvrSmootheningProof`.
