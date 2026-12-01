# Ordinary double points under extension of the base field

The module `Langlands.AbelianScheme.OrdinaryDoublePointBaseChange` proves
that ordinary double points (`IsOrdinaryDoublePoint`,
`Langlands/AbelianScheme/SemistableCurve.lean`) are preserved by base change
along an extension of fields.

## Main result

`isOrdinaryDoublePoint_of_isPullback` has the following data: fields `K`
and `k` with an algebra structure `K → k`, and a scheme `Y` with a morphism
`p : Y ⟶ Spec K` locally of finite type. It takes a cartesian square

```
P --a--> Y
|b       |p
v        v
Spec k --> Spec K
```

whose bottom map is `Spec.map` of `algebraMap K k`. If `a y` is an
ordinary double point of `Y` over `K`, then `y` is an ordinary double point
of `P` over `k`. No condition on the fields is assumed; in particular they
need not be algebraically closed.

## Transport along stalk isomorphisms

`IsOrdinaryDoublePoint p x` uses the `k`-algebra structure on the stalk
`𝒪_{X,x}` given by `Langlands.AlgebraicGeometry.Picard.stalkAlgebraOver p x`.
For `f : X₁ ⟶ X₂` and `p₂ : X₂ ⟶ Spec k`, the stalk map
`𝒪_{X₂,f x} → 𝒪_{X₁,x}` is a `k`-algebra map for the structures defined
by `p₂` and `f ≫ p₂` (`stalkMap_comp_stalkAlgebraOver`). The proof applies
`Spec`, which is faithful, and uses Mathlib's
`Scheme.SpecMap_stalkMap_fromSpecStalk`. When the stalk map is invertible,
as for open immersions and isomorphisms, it is a `k`-algebra isomorphism
(`stalkAlgEquivOfIsIso`). It carries maximal ideal onto maximal ideal, so
it induces an isomorphism of completions
(`QuotientPowEquiv.adicCompletionEquiv`). Hence
`isOrdinaryDoublePoint_comp_iff`: `x` is an ordinary double point for
`f ≫ p₂` if and only if `f x` is one for `p₂`.

## The affine case

For a `K`-algebra `A` and a point `x` of `Spec A`, the `K`-algebra
structure on the stalk of `Spec A` over `Spec K` is `K → A → 𝒪_x`, where
`A → 𝒪_x` is Mathlib's `StructureSheaf.toStalk`
(`stalkAlgebraOver_spec_algebraMap`), by Mathlib's
`Spec.fromSpecStalk_eq'`. The stalks of `Spec A` and of `Spec (k ⊗[K] A)`
are localizations at the corresponding primes
(`StructureSheaf.IsLocalization.to_stalk`).
`isOrdinaryDoublePoint_spec_tensor` then applies
`nonempty_adicCompletion_baseChange_nodeRing`
(`Langlands.AbelianScheme.NodeCompletionBaseChange`). It takes `A`
noetherian and a point `q` of `Spec (k ⊗[K] A)`, whose image in `Spec A`
is the inverse image of `q` under `a ↦ 1 ⊗ a`.

`isOrdinaryDoublePoint_of_isPullback_spec` treats a cartesian square over
`Spec A`. The square identifies `P` with `Spec (k ⊗[K] A)` through Mathlib's
`pullbackSpecIso`, compatibly with both projections. The transport lemma
applied to this isomorphism reduces to `isOrdinaryDoublePoint_spec_tensor`.

## The general case

Choose an affine open `U` of `Y` containing `a y`. The square restricts to
a cartesian square over `U` with top map `a ∣_ U` from the open
`a ⁻¹ᵁ U` of `P` (Mathlib's `isPullback_morphismRestrict` pasted with the
given square). Let `A = Γ(U, ⊤)`, with the `K`-algebra structure
`Langlands.AlgebraicGeometry.SchemeFiberGeometry.affineStructureMap`. It is
of finite type over `K` (`affineStructureMap_finiteType`), hence
noetherian. The isomorphism `U ≅ Spec A` lies over `Spec K`
(`isoSpec_hom_affineStructureMap`), so pasting gives a cartesian square
over `Spec A`. The transport lemma moves the ordinary double point from `Y`
to `U` along the open immersion `U.ι`, and then to `Spec A` along the
isomorphism. The affine case gives an ordinary double point of `a ⁻¹ᵁ U`
over `k`, and the transport lemma for the open immersion `(a ⁻¹ᵁ U).ι`
moves it to `P`.
