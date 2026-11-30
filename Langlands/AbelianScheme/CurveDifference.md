# The difference map of a curve mapping to an abelian scheme

Module `Langlands.AbelianScheme.CurveDifference`, namespace
`Langlands.AbelianScheme`.

Let `S` and `C` be schemes in universe `u`, `c : C ⟶ S` a morphism, `A` an
abelian scheme over `S` (an `AbelianScheme S`) and `i : C ⟶ A.X.left` a
morphism of schemes with `hi : i ≫ A.X.hom = c`, that is, an `S`-morphism
from `C` to `A`. The module defines the difference map
`C ×_S C ⟶ A`, `(P₁, P₂) ↦ i(P₁) - i(P₂)`, and proves that it is a morphism
over `S` vanishing on the diagonal.

## Group law on morphisms

`A.X` is a commutative group object of `Over S`. For an object `T` of
`Over S`, the morphisms `T ⟶ A.X` (the `S`-morphisms from `T` to `A`) form a
group by Mathlib's instance `CategoryTheory.Hom.group`, scoped in
`CategoryTheory.MonObj`: the product of `x` and `y` is `lift x y ≫ μ`, the
unit is `toUnit T ≫ η` and the inverse of `x` is `x ≫ ι`. The group law of
`A` is written multiplicatively, so the difference `i(P₁) - i(P₂)` of
additive notation is the quotient `x / y` in this group.

The fibre product `pullback c c` (that is, `C ×_S C`) is an object of
`Over S` through `pullback.fst c c ≫ c`, which equals
`pullback.snd c c ≫ c` by `pullback.condition`.

## Declarations

- `curveFirstPoint A c i hi : Over.mk (pullback.fst c c ≫ c) ⟶ A.X` is the
  `S`-morphism with underlying morphism `pullback.fst c c ≫ i`,
  `(P₁, P₂) ↦ i(P₁)`.
- `curveSecondPoint A c i hi : Over.mk (pullback.fst c c ≫ c) ⟶ A.X` is the
  `S`-morphism with underlying morphism `pullback.snd c c ≫ i`,
  `(P₁, P₂) ↦ i(P₂)`. It lies over `S` because
  `pullback.snd c c ≫ c = pullback.fst c c ≫ c`.
- `curveDifference A c i hi : pullback c c ⟶ A.X.left` is the underlying
  morphism of schemes of `curveFirstPoint A c i hi / curveSecondPoint A c i hi`,
  that is, `(P₁, P₂) ↦ i(P₁) - i(P₂)`.
- `curveDifference_comp_hom A c i hi`:
  `curveDifference A c i hi ≫ A.X.hom = pullback.fst c c ≫ c`. This is the
  compatibility `Over.w` of the morphism
  `curveFirstPoint A c i hi / curveSecondPoint A c i hi` in `Over S`. The
  attribute `reassoc` also gives the version composed with a further
  morphism, and both are `simp` lemmas.
- `diagonal_comp_curveDifference A c i hi`:
  `pullback.diagonal c ≫ curveDifference A c i hi = c ≫ η[A.X].left`, that is,
  the difference map vanishes on the diagonal.

These are the first two conditions that `IsAlbanese` (module
`Langlands.AbelianScheme.CurveAlbanese`) imposes on a morphism
`C ×_S C ⟶ B` before it may be factored through the Albanese pair.

## Proof of `diagonal_comp_curveDifference`

Let `d : Over.mk c ⟶ Over.mk (pullback.fst c c ≫ c)` be the morphism in
`Over S` with underlying morphism `pullback.diagonal c`. Composing with the
diagonal turns both projections into the identity of `C`, so
`d ≫ curveFirstPoint A c i hi` and `d ≫ curveSecondPoint A c i hi` both have
underlying morphism `i` and are equal. Mathlib's `GrpObj.comp_div` gives
`d ≫ (x / y) = (d ≫ x) / (d ≫ y)`, and the quotient of an element by itself is
the unit, `toUnit (Over.mk c) ≫ η[A.X]` (`Hom.one_def`). Taking underlying
morphisms of schemes, the underlying morphism of `toUnit (Over.mk c)` is `c`,
which gives the equation.

## Relation to the source

J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (Storrs, 1984),
Springer 1986, author's revision of June 12, 2021 (registered as
`milne-jacobian-varieties-1986-author-2021`):

- §6 (PDF p. 20): for a curve `C` with a rational point `P`, the map
  `F : C × C → J` is `(P₁, P₂) ↦ f^P(P₁) - f^P(P₂)`; it is zero on the
  diagonal. `curveDifference` is the same construction for an arbitrary
  `S`-morphism `i` in place of the canonical map `f^P : C → J`.
- Proposition 6.4 (PDF p. 20) factors every map `φ : C × C → A` to an abelian
  variety with `φ(Δ) = 0` through `F`. In the proof of Theorem 10.1 (PDF
  p. 34), "the map `J → A` arising from the inclusion of `C` into `A`" is the
  homomorphism that Proposition 6.4 gives for `φ` the difference map of the
  inclusion `C ⊆ A`; `curveDifference` is that `φ`, and the two lemmas are the
  hypotheses of Proposition 6.4 in the form used by `IsAlbanese`.
