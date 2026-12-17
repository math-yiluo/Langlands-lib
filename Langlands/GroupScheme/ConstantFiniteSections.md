# Sections of a finite constant group scheme and locally constant functions

For a finite type `G`, the constant scheme `ConstantFinite.space S G` over `S` is the
disjoint union of copies of `S` indexed by `G`, and `ConstantFinite.point T i` is the
section of a test `T` over `S` through the summand labelled `i` (both from
[`ConstantFinite`](ConstantFinite.md)). This module identifies all sections over a test
with the locally constant functions on it: a section of a constant scheme over `T` is the
same as a locally constant labelling of the points of `T`. This is the standard
description of the functor of points of a constant scheme.

## Gluing along the fibres of a locally constant function

For `d : LocallyConstant T.left G`, the fibres `fibre d i = {t | d t = i}` are open and
cover `T.left`; `fibreHom d i` is the inclusion of a fibre as a test over `S`, on which
`d` is the constant `i` (`comap_fibreHom`).

- `hom_ext_of_const`: two morphisms `T ⟶ Z` agree once they agree after every
  `f : U ⟶ T` on which `d` becomes constant. The proof applies this to the fibre
  inclusions and uses that the fibres form an open cover.
- `exists_glue`, `glue`, `comp_glue_of_eq`: a family `φ : G → (T ⟶ Z)` glues to one
  morphism that agrees with `φ i` wherever `d` is constant with value `i`. On the
  overlap of two different fibres the pullback is empty (a point of it would have two
  labels), so the compatibility condition is vacuous there. The open-cover gluing
  `glueMorphisms` produces the underlying morphism of schemes, and it is a morphism
  over `S` because it is one on each fibre.

## Sections

From here on `G` is finite.

- `sectionOf d` is the morphism glued from the constant sections `point _ i`.
  `comp_sectionOf_of_eq` describes it on a test where `d` is constant,
  `sectionOf_const` says that a constant function gives `point T i`, and
  `comp_sectionOf` says that restricting along `f` corresponds to `d.comap f`.
- `sectionOf_injective`: a point `t` is sent into the summand labelled `d t`
  (`sectionOf_apply_mem`), and distinct summands are disjoint (`eq_of_mem_range`).
- `label` takes a point of the constant scheme to the index of its summand, and
  `labels y` is the locally constant function `t ↦ label (y t)`. Its fibres are the
  preimages of the open summands. `sectionOf_labels` shows `sectionOf (labels y) = y`.
- `sectionEquiv : LocallyConstant T.left G ≃ (T ⟶ space S G)` packages the two
  constructions as a bijection.

When `G` is a group, the group structure on points of `ConstantFinite.group S G` is
computed summand by summand, so `sectionOf_mul` holds, and `sectionMulEquiv` is the
bijection as a multiplicative equivalence; `sectionMulEquiv_apply` unfolds it.
