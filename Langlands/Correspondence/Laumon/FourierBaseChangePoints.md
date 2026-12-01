# Points of the affine line under rational points of a constant field extension

Module `Langlands.Correspondence.Laumon.FourierBaseChangePoints`. It proves
`FourierBaseChangePointsStatement` (module `Langlands.Correspondence.Laumon.FourierRankComparisons`)
as the theorem `fourierBaseChangePoints`.

## Mathematics

Laumon 1987, proof of Proposition (2.3.1.1), pp. 158–159, computes the stalk of the transform at a
closed point of the line through a rational point over a finite extension `k₁` of the finite field
`k`. Let `A = 𝔸¹_k` and, for `a₁ ∈ k₁`, let `z(a₁) = fourierBaseChangePoint k k₁ a₁` be the image of
the rational point `a₁` of `A_{k₁}` under the base change map `A_{k₁} → A`. The statement has three
parts:

1. `z(a₁)` has a finite residue field (it lies in `finitePoints`), and the reflection `x ↦ -x` maps
   `z(a₁)` to `z(-a₁)`;
2. the reflection fixes the origin `fourierPoint k 0`;
3. for a point `x` of `A` with finite residue field, at most `deg(x) = [κ(x) : k]` elements `a₁ ∈ k₁`
   satisfy `z(a₁) = x`.

## Proof

The composite `Spec k₁ → A_{k₁} → A` of the rational point `a₁` (`rationalPointHom k₁ a₁`) and the
base change map (`fourierLineBaseChange k k₁`) is the `k₁`-valued point of `A` over `k` whose
coordinate is `a₁`, that is `(AffineSpace.fieldPointsEquiv k k₁).symm a₁` of weil-conjectures
(`rationalPointHom_comp_fourierLineBaseChange`, from `AffineSpace.homOfVector_map`). So `z(a₁)` is
the image of the closed point of `Spec k₁` under that `k₁`-valued point
(`fourierBaseChangePoint_eq_base`).

* *Closedness.* `fourierBaseChangePoint_mem_finitePoints` (module
  `Langlands.Correspondence.Laumon.FourierLissityReduction`).
* *Reflection.* The reflection `affineLine.neg k` of weil-conjectures is `AffineSpace.neg`, the
  morphism over `Spec k` with coordinate `-t`. Composed with the `k₁`-valued point of coordinate
  `a₁` it gives a morphism over `Spec k` with coordinate `-a₁`, so by `AffineSpace.hom_ext` it is
  the `k₁`-valued point of coordinate `-a₁` (`fieldPointsEquiv_symm_comp_neg`). Taking the image of
  the closed point gives `fourierNegation_base_fourierBaseChangePoint`.
* *Origin.* The rational point `0` is the zero section `AffineSpace.zeroSection`, and
  `AffineSpace.zeroSection_comp_neg` says the reflection fixes it
  (`fourierNegation_base_fourierPoint_zero`).
* *Count.* The map `a₁ ↦ (fieldPointsEquiv k k₁).symm a₁` is injective (it is an equivalence) and
  sends `{a₁ | z(a₁) = x}` into the `k₁`-valued points of `A` over `k` lying over `x`. There are at
  most `deg(x)` of these by `Scheme.Hom.card_fieldPoints_base_eq_le` (weil-conjectures, module
  `WeilConjectures.PointCountFiber`): such a point is determined by the `k`-embedding `κ(x) → k₁`
  it induces, and there are at most `[κ(x) : k]` of those. This is
  `ncard_fourierBaseChangePoint_eq_le`. The set of `k₁`-valued points is finite because it is in
  bijection with the finite field `k₁`.

`fourierBaseChangePoints` assembles the three parts. Its axioms are `propext`, `Classical.choice`
and `Quot.sound`.
