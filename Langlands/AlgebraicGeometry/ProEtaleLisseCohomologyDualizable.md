# Complexes with lisse cohomology sheaves are dualizable

The module `Langlands.AlgebraicGeometry.ProEtaleLisseCohomologyDualizable` proves that a bounded
`ℚ̄_ℓ`-complex on the pro-étale site of a scheme is dualizable as soon as its cohomology sheaves
are lisse. This is the classical fact that a complex whose cohomology sheaves are local systems
is a perfect complex: it is built from its shifted cohomology sheaves by finitely many
extensions, and a local system of finite rank is dualizable.

Notation: `X` is a scheme, `D(X)` the derived category of module objects over the pro-étale
coefficient ring `condensedRingObj (Profinite.padicAlgClRingObj ℓ) X` of weil-conjectures, with
its derived tensor product; `ProEtale.CondensedRing.ambientDualizable ℓ X` is the property of an
object of `D(X)` of being dualizable there. `Dᵇc(X)` is the full subcategory of bounded
constructible complexes, `Hⁿ(K)` is the `n`-th cohomology sheaf
`Langlands.Henniart.Laumon.curveCohomologySheaf ℓ X K n`, an `ℓ`-adic sheaf, and lisse means
`ProEtale.IsAdicLisseSheaf`. For an open `U` of `X`, `L(U.ι)^*` is the derived restriction.

All declarations are in the namespace `Langlands.ProEtale`.

## Statements

| Declaration | Statement |
| --- | --- |
| `isDualizable_singleFunctor_obj_of_isLocallyFree` | a locally free module object placed in any degree `n` is dualizable in `D(X)` |
| `isDualizable_of_bounded_of_isLocallyFree` | a bounded object of `D(X)` whose cohomology objects are all locally free is dualizable in `D(X)` |
| `isDualizable_obj_of_isAdicLisseSheaf` | for `K ∈ Dᵇc(X)` with every `Hⁿ(K)` lisse, the underlying complex `K.obj` is dualizable in `D(X)` |
| `isDualizable_of_isAdicLisseSheaf` | for `Z` separated of finite type over a field `k` of positive characteristic `p ≠ ℓ` and `K ∈ Dᵇc(Z)` with every `Hⁿ(K)` lisse, `K` is dualizable in `Dᵇc(Z)` |
| `isDualizable_upperStar_overRestrictι_of_isAdicLisseSheaf` | for `Y` separated of finite type over a field `k` of positive characteristic `p ≠ ℓ`, `K ∈ Dᵇc(Y)` and an open `U` with every `(U.ι)^* Hⁿ(K)` lisse, the restriction of `K` to `U` is dualizable in `Dᵇc(U)` |
| `isDualizable_leftDerivedUpperStar_ι_of_isAdicLisseSheaf` | under the same hypotheses (in particular `k` of positive characteristic `p ≠ ℓ`), the same restriction, `L(U.ι)^* K.obj`, is dualizable in `D(U)` |

The first three theorems hold over an arbitrary scheme `X`. The last three are relative to a
field `k` of positive characteristic `p ≠ ℓ`: they assume `Fact (ringChar k).Prime` and
`Fact (ringChar k ≠ ℓ)`, the setting of the finite base fields used in the applications.

The hypothesis of the last two theorems is the one used for the open `U` in
`Langlands.Henniart.Laumon.InfiniteFourierChartAcyclicityStatement` (module
`Langlands.Correspondence.Laumon.KernelAcyclicity`): the restriction to `U` of every cohomology
sheaf of `K` is lisse.

## Proofs

- `isDualizable_singleFunctor_obj_of_isLocallyFree`. A locally free module object is dualizable
  in the category of module objects (`ProEtale.IsLocallyFree.isDualizable`). The single complex
  in degree `n` is a bounded complex of dualizable objects (its other terms are zero), hence its
  image in the derived category is dualizable (`DerivedCategory.isDualizable_Q_obj`, used with
  the braiding `DerivedCategory.braidedCategory'`). This is the argument of weil-conjectures'
  `ProEtale.CondensedRing.isDualizable_singleFunctor_of_isLocallyFree`, which treats degree `0`
  in `Dᵇc`.
- `isDualizable_of_bounded_of_isLocallyFree`. By the truncation triangles a bounded object of
  `D(X)` is an iterated extension of its shifted cohomology objects
  (`DerivedCategory.exists_iteratedExtensions_of_bounded`, for the property "locally free", which
  is closed under isomorphisms by `ProEtale.IsLocallyFree.of_iso`). The dualizable objects of
  `D(X)` form a triangulated subcategory closed under isomorphisms (the instances on
  `ambientDualizable` in `WeilConjectures.TraceFormula.FieldDualizable`), and they contain the
  shifted locally free objects by the first theorem, so they contain all iterated extensions
  (`DerivedCategory.iteratedExtensions_le`).
- `isDualizable_obj_of_isAdicLisseSheaf`. A lisse `ℓ`-adic sheaf is a locally free module object
  (`ProEtale.IsAdicLisseSheaf.isLocallyFree`). The cohomology object `Hⁿ(K.obj)` is isomorphic
  to the module object of `Hⁿ(K)` by the counit of the equivalence
  `ProEtale.adicSheafEquivCondensedMod`, and bounded constructible complexes are bounded; the
  second theorem applies.
- `isDualizable_of_isAdicLisseSheaf`. An object of `Dᵇc(Z)` is dualizable exactly when it is
  dualizable in the ambient derived category
  (`ProEtale.CondensedRing.isDualizable_iff_isDualizable_obj`).
- `isDualizable_upperStar_overRestrictι_of_isAdicLisseSheaf` and
  `isDualizable_leftDerivedUpperStar_ι_of_isAdicLisseSheaf`. The cohomology sheaves commute with
  the restriction to `U` (`Langlands.Henniart.Laumon.curveCohomologySheafUpperStarIso`), so the
  restriction of `K` to `U` has lisse cohomology sheaves; the previous theorems apply, and the
  ambient form uses the compatibility of the restriction on `Dᵇc` with the derived restriction
  (`ProEtale.CondensedRing.boundedConstructibleUpperStarCompatibility`).

All six theorems report only `propext`, `Classical.choice` and `Quot.sound` under
`#print axioms`.
