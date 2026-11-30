# The generic-fibre comparison and changes of coefficients

Module `Langlands.Correspondence.Laumon.NearbyGenericFibreCoefficients`. It proves the fifth
part of `NearbyGenericFibreComparisonStatement` ([statement](NearbyGenericFibre.md)). Let
`a : Λ ⟶ Λ'` be a map of commutative condensed rings, let
`T_a = L(Mod.extendScalars (coefficientMap a _))`, and let `K` be a complex on `X^nr`. Then
`T_a` of the generic-fibre comparison at `K`, followed by the weil-conjectures
`NearbyCyclesModel.extendScalarsComparison` of `M_a` at `K`, equals
`chartNearbyCyclesCoefficientMap f a K` followed by the comparison at `T_a K`
(`nearbyGenericFibreComparison_extendScalars`).

## Results

- `chartNearbyCyclesCoefficientMap_eq`: the Library map `chartNearbyCyclesCoefficientMap f a K`
  is `NearbyCyclesModel.extendScalarsComparison a K` of `M_s = traitNearbyModel ι f`. The two
  definitions differ by one instance of `Functor.map_comp`: the first has the composite of two
  images under `L(i)^*` where the second has the image of the composite. The proof rewrites with
  `Functor.map_comp` and closes by `rfl`.
- `exchange_extendScalars_aux`: the diagram chase in arbitrary categories. It concerns
  comparisons `I'⁻¹ ≫ α ≫ Ψ_M(I)` built from a transformation `α : Ψ_N ⋙ L1' ⟶ L1 ⋙ Ψ_M` and
  isomorphisms `I : L1 ≅ 𝟭`, `I' : L1' ≅ 𝟭`, with the analogous data `α'`, `J`, `J'` after a
  change of coefficients `T`, `T'`. It has comparisons `δ`, `δ'` of `T`, `T'` with `L1`, `L1'`,
  and coefficient comparisons `Φ_M`, `Φ_N` of the nearby cycles. Its hypotheses are: the exchange
  square `hX` relating `α` and `α'`; the naturality `hnat` of `Φ_M`; and the compatibilities
  `hid`, `hid'` of `δ`, `δ'` with the identifications. Under them, `T'` of the comparison
  followed by `Φ_M` is `Φ_N` followed by the comparison for the new coefficients. The proof
  rewrites with these hypotheses and the naturality of `J'⁻¹`.
- `nearbyGenericFibreComparison_extendScalars`: the instance of the chase with
  `α = (algebraicGenericFibreHom ι f).pullbackExchange Λ`, `α'` the same for `Λ'`, `I`, `I'`,
  `J`, `J'` the identifications `leftDerivedUpperStarId` on `X^nr` and on its special fibre for
  `Λ` and for `Λ'`, and `δ`, `δ'` the (Pull) isomorphisms `derivedUpperStarExtendScalarsIso a 𝟙`.
  The hypotheses come from:
  - the weil-conjectures theorem `NearbyCyclesModel.Hom.extendScalars_map_pullbackExchange_app`
    for `algebraicGenericFibreHom ι f`, which is the exchange square;
  - `extendScalarsComparison_naturality` for `M_a` at the identification `L(𝟙)^* K ≅ K`;
  - `derivedUpperStarExtendScalarsIso_id_hom_app_comp` on `X^nr` and on its special fibre
    ([`NearbyCyclesExtendScalarsId`](NearbyCyclesExtendScalarsId.md));
  - `chartNearbyCyclesCoefficientMap_eq`.

## How the instance is checked

The statement elaborates the extensions of scalars and the derived categories with instance terms
that differ from those of the weil-conjectures theorems, though they are definitionally equal.
Examples are `ModuleObjectRingedComparison.coefficientMonoid` against `Functor.monObjObj`, and
the category instance on derived categories. Objects are also written differently: `(𝟭 _).obj X`
against `X`, and the unfolded nearby-cycles functor against `Ψ.obj K`. Given the concrete
isomorphisms, `exact exchange_extendScalars_aux …` exceeds the heartbeat limit. Comparing
applications of `NatTrans.app` or `Functor.map` with differing arguments unfolds the large
isomorphisms they are applied to, both in the elaborator and in the kernel.

The proof therefore first reverts the hypotheses into the goal. It then replaces each
isomorphism and comparison map by a variable: `chartNearbyCyclesCoefficientMap f a K`, the
comparisons `extendScalarsComparison` of `M_s` at `K` and of `M_a` at `K` and at `L(𝟙)^* K`,
both pullback exchanges, both (Pull) isomorphisms and the four identifications. This uses the
tactic `generalize_unchecked`
([`Langlands.Tactic.GeneralizeUnchecked`](../../Tactic/GeneralizeUnchecked.md)). The
generalized goal is closed by `id (fun … => exchange_extendScalars_aux …)`. The elaborator and
the kernel compare the lemma with the goal while these maps are opaque variables, so only the
cheap differences of functors, objects and instances remain. Lean's `generalize` exceeds the
heartbeat limit on this goal already in its search for occurrences (`Lean.Meta.kabstract`), which
visits the goal as a tree, without sharing.
