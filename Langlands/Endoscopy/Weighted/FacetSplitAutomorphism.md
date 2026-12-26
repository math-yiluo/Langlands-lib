# Root-datum automorphisms of a split chart from a transport weight

Module `Langlands.Endoscopy.Weighted.FacetSplitAutomorphism`.

The module constructs, from a lattice automorphism `w` of the characters that permutes the
roots of a split pinning and is compatible with the coroots, the automorphism `lift ϑ ∘ Ad n`
of the group that the realization of a tame operator by a split chart asks for
(`Langlands.Endoscopy.Weighted.Facet.SplitChart.Realizes`, module
`Langlands.Endoscopy.Weighted.FacetGeometricPieces`), and computes how it moves torus points,
toral vectors and weight spaces. Here `ϑ` is a based automorphism of the root datum, `lift ϑ`
its lift to the pinned group (`SplitPinning.basedRootDatumAutLift`) and `n` a point
normalizing the torus. The underlying mathematics is the standard description of the
automorphism group of a pinned split reductive group as the semidirect product of the
adjoint group and the automorphisms of the based root datum: every automorphism of the root
datum is a based one composed with an element of the Weyl group, and Weyl elements are
realized by points of the normalizer of the torus.

## Root pairings

- `autOfWeight P f e hroot hcoroot`: the automorphism of a root pairing `P` over `ℤ` with
  weight map `f` and index permutation `e`, given that `f` carries the root of `i` to that of
  `e i` and is compatible with the pairing against coroots
  (`⟨f x, α∨_{e i}⟩ = ⟨x, α∨_i⟩`). Morphisms of root pairings in Mathlib are contravariant on
  coweights, so the stored coweight map is the transpose `fᵗ` (built from `f.dualMap`, with
  `⟨x, fᵗ y⟩ = ⟨f x, y⟩`), which sends `α∨_{e i}` to `α∨_i`; the forward action on coroots,
  sending `α∨_i` to `α∨_{e i}`, is its inverse `(f⁻¹)ᵗ`. `autOfWeight_weightEquiv` and
  `autOfWeight_indexEquiv` record its weight map and index permutation.

## A split pinning (section `Pinning`)

For a split pinning `p` over a field:

- `inv_basedRootDatumProjection_mul_mem`: for an automorphism `δ` of the root datum, the
  quotient of `δ` by its based projection `p.basedRootDatumProjection δ` lies in the Weyl
  group.
- `exists_isNormalizingPoint`: every element of the Weyl group is the character action
  `characterAut σ` of the torus automorphism `σ` of some point `n` normalizing the torus
  (`IsNormalizingPoint p.inclusion n σ`).
- `lift_conj_point`, `characterValue_lift_conj`, `conj_torusPoint`, `lift_conj_mul_point`:
  conjugating a torus point `h` by `n` (or by `n · s` with `s` a torus point) and applying
  `lift ϑ` gives the torus point `h ≫ σ ≫ τ_ϑ`, with `τ_ϑ` the torus automorphism of `ϑ`,
  and character values transform by `χ ↦ ϑ (characterAut σ χ)`.
- `weightSpace_groupHom_comp_le`, `lift_mem_weightSpace`,
  `lift_basePointAdjoint_mem_weightSpace`: `lift ϑ` carries the weight space of `χ` into
  that of `ϑ χ`, and `lift ϑ ∘ Ad n` carries it into that of `ϑ (σ⁻¹ ≫ χ)`.
- `lift_toralVector`, `isToralTangent_injective`, `lift_adjoint_toralVector`,
  `isToralTangent_lift_conj`: `lift ϑ ∘ Ad (n s)` moves toral vectors by the two torus
  automorphisms, so their coordinates are read through the composite action on characters;
  a toral tangent vector is determined by its coordinates.
- `adjoint_torusPoint_of_mem_weightSpace`, `lift_adjoint_of_mem_weightSpace`: a torus point
  `s` acts on the weight space of `χ` by `χ(s)`, so on that weight space
  `lift ϑ ∘ Ad (n s) = χ(s) · lift ϑ ∘ Ad n`.
- `exists_smul_eq_of_mem_rootWeightSpace`: every vector of a root line is a multiple of a
  given nonzero one.
- Auxiliary identities `groupHom_hom_inv_hom`, `groupHom_inv_hom_hom`, `targetMap_comp'`,
  `lieKernelMapLinear_ofId_self'`.

## Levi coordinates

In namespace `Langlands.Endoscopy.Weighted.LeviCoordinates`, for Levi coordinates
`L : LeviCoordinates p D R`:

- `transportAut L w ι hroot hcoroot`: the automorphism of the root datum of `p` which, in the
  coordinates `L`, is `w`, permuting the roots of `R` by `ι`; `transportAut_weightEquiv`,
  `index_transportAut` describe it, and `transportAut_isOfFinOrder` shows it has finite order
  when `w` does.
- `exists_frame`: for such `w` of finite order there are a based automorphism `ϑ` of finite
  order and a point `n` normalizing the torus through `σ` with
  `ϑ (characterAut σ χ) = L.conjugate w χ` for all characters `χ`. The proof takes
  `ϑ = p.basedRootDatumProjection (transportAut …)`, which has finite order as the image of an
  element of finite order under a monoid homomorphism, and realizes the Weyl element
  `ϑ⁻¹ · transportAut …` by `exists_isNormalizingPoint`.

## Split charts

In namespace `Langlands.Endoscopy.Weighted.Facet.SplitChart`, for `S : SplitChart R k`:

- `autLie_adjoint`: `S.autLie α ∘ Ad g` computed on the base change to `k̄`.
- `realizes_torus_of_frame`: if `ϑ ∘ σ` acts on characters by the weight `t.weight τ`, the
  point `n · s` satisfies the torus clause of `S.Realizes t v` at `τ`, with
  `h' = h ≫ σ ≫ τ_ϑ`.
- `realizes_lie_of_frame`: the point `n · s` satisfies the Lie clause of `S.Realizes t v` at
  `τ` as soon as `lift ϑ ∘ Ad (n s)` carries each root vector `S.raw a` to
  `(t.residue τ a · τ.multiplier (-v(α_a))) • S.raw (t.index τ a)`; on the toral part the
  action is forced by the torus computation above.
