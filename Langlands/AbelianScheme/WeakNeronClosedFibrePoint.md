# A scheme with the weak Néron mapping property has a point over the closed point

The module `Langlands.AbelianScheme.WeakNeronClosedFibrePoint` proves one theorem, in the
namespace `Langlands.AbelianScheme`.

`exists_closedFibre_point_of_weakNeronMappingProperty R K B W e hW` assumes the following:
- `R` is a local ring and `K` an `R`-algebra which is a field;
- `B` is an abelian scheme over `Spec K`;
- `W` is a scheme over `Spec R`;
- `e : B.X ≅ (Over.pullback (specGenericFibreInclusion R K)).obj W` is an isomorphism over
  `K` between `B` and the generic fibre `W ×_R K` of `W`;
- `hW : WeakNeronMappingProperty R K W.hom` holds.

The conclusion is that some point `w` of `W` satisfies
`W.hom.base w = IsLocalRing.closedPoint R`, so the closed fibre of `W` is nonempty.

## Proof

Apply the weak Néron mapping property (module `Langlands.AbelianScheme.WeakNeronMappingProperty`)
to the smooth `R`-scheme `T = Spec R` with structure morphism `𝟙 (Spec R)`. The required
morphism `uK` from the generic fibre of `T` to the generic fibre of `W` over `K` is the
`K`-point of `W ×_R K` obtained from the unit section of `B`:
`pullback.snd (𝟙 _) _ ≫ η[B.X].left ≫ e.hom.left`. It lies over `K` because `η[B.X]` and
`e.hom` are morphisms of `Over (Spec K)`.

The property gives an open `V` of `Spec R` and an `R`-morphism `v : V ⟶ W`. Moreover `V`
meets every irreducible component of the closed fibre
`{x : Spec R // x = closedPoint R}` of `T`. By Mathlib's
`exists_mem_irreducibleComponents_subset_of_isIrreducible`, applied to the singleton of the
closed point, this closed fibre has an irreducible component. So `V` contains a point `x`
of the closed fibre, and `w = v(x)` lies over `x`, the closed point, because `v` is a
morphism over `Spec R`.

## Provenance

The module is an internal derivation from the definition `WeakNeronMappingProperty`. It is
the argument by which the page of `Langlands.AbelianScheme.OmegaMinimalOpenStatement` obtains
a point of the closed fibre for its condition 2: the weak Néron mapping property applied to
`T = Spec R` and the unit section of `B`. Only the unit section of `B` is used; smoothness,
properness and commutativity of `B` play no role.
