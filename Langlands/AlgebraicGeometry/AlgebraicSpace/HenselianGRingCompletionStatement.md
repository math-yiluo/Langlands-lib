# Henselian fields with a G-ring valuation ring are algebraically closed in their completion

`HenselianGRingAlgebraicallyClosedInCompletionStatement` states the second case of the
remark after Corollary 5.12 of Brian Conrad, *Weil and Grothendieck approaches to adelic
points* (December 31, 2011), printed p.20. The registered source is
`conrad-2011-weil-grothendieck-adelic-points`, SHA-256
`fe4a9193aff4ef575665b40971f3da32f850a74d87b3f2d0fa28bba26b9cbabb`. The module only
states the result and contains no proof.

Conrad's sentence (printed p.20) reads: "The hypothesis that `k` is algebraically closed
in `k̂` holds if `char(k) = 0` or `k` is non-archimedean with an excellent valuation
ring." Here `k` is a henselian valued field, the standing hypothesis of Corollary 5.12.
The first case is `HenselianCharZeroAlgebraicallyClosedInCompletionStatement` in
`HenselianFinitePointProperStatement.lean`. This module states the second case.

## Objects

- `K : Type u` is a nontrivially normed field with `IsUltrametricDist K`: the norm of
  `K` satisfies the ultrametric inequality, so `K` is non-archimedean.
- `O : Subring K` with `∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1` is the valuation ring of `K`, the
  closed unit ball. This is the convention of
  `HenselianIffValuationRingHenselianStatement` in
  `Langlands/AlgebraicGeometry/PointTopology/HenselianValuedFieldPropertiesStatement.lean`.
- `IsHenselianValuedField K` (from
  `Langlands/AlgebraicGeometry/PointTopology/HenselianEtalePointStatement.lean`) says
  that the norm of `K` extends uniquely to an absolute value on every algebraic
  extension field. This is Conrad's definition of a henselian valued field (printed
  p.14).
- `IsGRing O` (from `Langlands/CommutativeAlgebra/RegularRingMaps.lean`) says that `O`
  is Noetherian and that, for every prime ideal `p` of `O`, the canonical map from the
  localization `O_p` to its completion at the maximal ideal is flat with geometrically
  regular fibres. This is the Stacks Project's definition of a G-ring (More on Algebra,
  Definition 15.51.1, Tag 07GG).
- `UniformSpace.Completion K` is Mathlib's completion `K̂` of `K` for the uniform
  structure of its norm, a field and a `K`-algebra. `algebraicClosure K K̂` is Mathlib's
  intermediate field of the elements of `K̂` that are algebraic over `K`. The equation
  `algebraicClosure K (UniformSpace.Completion K) = ⊥` says that every element of `K̂`
  algebraic over `K` lies in `K`.

## The statement

`HenselianGRingAlgebraicallyClosedInCompletionStatement` says: for every nontrivially
normed field `K : Type u` with `IsUltrametricDist K` and every subring `O` of `K` whose
elements are exactly the `x` with `‖x‖ ≤ 1`, if `IsHenselianValuedField K` and
`IsGRing O`, then `algebraicClosure K (UniformSpace.Completion K) = ⊥`.

## Relation to the source and derived content

Conrad assumes that the valuation ring is excellent. The statement assumes only that it
is a G-ring. This is a weaker hypothesis, so the statement implies Conrad's assertion.
An excellent ring is a G-ring by definition: Grothendieck and Dieudonné, *Éléments de
géométrie algébrique* IV, Seconde partie (1965), Définition 7.8.2, printed p.214
(registered source `grothendieck-dieudonne-ega-iv2-1965`, SHA-256
`c3e960aa1c5c37046e8892d8a3cac098e2738164136b5cdaa5d5d893f89931da`), call a ring `A`
excellent if it is Noetherian and satisfies three conditions, the second of which is:
"Pour tout idéal premier `p` de `A`, les fibres formelles de `A_p` sont géométriquement
régulières." The formal fibres of the Noetherian local ring `A_p` are the fibres of
`Spec` of its completion over `Spec(A_p)`, and the completion of a Noetherian local ring
is flat. So a Noetherian ring with condition (ii) is a G-ring in the sense of `IsGRing`.
Conditions (i) (universally catenary) and (iii) (a condition on regular loci) are not
used.

`IsGRing` tests geometric regularity on finite purely inseparable extensions of the
residue field, as explained in `Langlands/CommutativeAlgebra/RegularRingMaps.md`. This
is the Stacks Project's criterion (Algebra, Lemma 10.166.1 and Definition 10.166.2).

Since `IsGRing O` includes that `O` is Noetherian, and the norm of `K` is nontrivial,
the valuation ring `O` in the statement is a discrete valuation ring. The statement
does not use this as a hypothesis.

Conrad gives no argument for the remark. In characteristic zero the conclusion follows
from the henselian hypothesis alone, by
`HenselianCharZeroAlgebraicallyClosedInCompletionStatement`. In characteristic `p` the
henselian hypothesis handles separable elements
(`HenselianSeparablyClosedInCompletionStatement`), and the G-ring hypothesis handles
`p`-th roots: the generic formal fibre of `O` is geometrically reduced, so an element
of `K` that is a `p`-th power in `K̂` is a `p`-th power in `K`.

Derived here: the name of the statement, the choice of the G-ring hypothesis in place
of excellence, and the presentation of the valuation ring as a subring `O` with its
membership condition.

## Not stated here

- Corollary 5.12 itself is `HenselianFinitePointProperStatement`, and the
  characteristic-zero case of the remark is
  `HenselianCharZeroAlgebraicallyClosedInCompletionStatement`, both in
  `HenselianFinitePointProperStatement.lean`.
- The module does not define excellent rings and does not state that particular rings
  are G-rings.
