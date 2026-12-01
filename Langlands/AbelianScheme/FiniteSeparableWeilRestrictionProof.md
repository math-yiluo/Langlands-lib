# Weil restriction of an abelian scheme along a finite separable field extension

`Langlands.AbelianScheme.finiteSeparableWeilRestriction` proves
`Langlands.AbelianScheme.FiniteSeparableWeilRestrictionStatement.{u}`. Let
`L → L'` be a finite separable extension of fields in `Type u`, and write
`g = Spec.algebraMap L L'`. For every abelian scheme `B'` over `Spec L'`
there are an abelian scheme `R` over `Spec L` and a homomorphism
`ε : (baseChange g).obj R ⟶ B'` such that, for every `T` over `Spec L`, the
map `p ↦ (Over.pullback g).map p ≫ (groupHom ε).hom.hom` from `T ⟶ R.X` to
`(Over.pullback g).obj T ⟶ B'.X` is bijective. The proof has no further
hypotheses.

## Implemented proof

Fix `L`, `L'`, the finiteness and separability hypotheses and `B'`, and let
`Y = B'.X`, a scheme over `Spec L'`. Its structure morphism is smooth,
proper and geometrically connected, so it is locally of finite type and
separated.

**Affine neighborhoods.** `Langlands.GroupScheme.fieldAmpleExistence`,
applied to the commutative group object `B'.toGrp` and these three
properties, gives an ample line bundle `M` on `Y.left`. Then
`hasFiniteAffineNeighborhoods_of_immersion_into_ample (𝟙 _) M hM` shows
that every finite set of points of `Y` lies in an affine open. This is the
hypothesis of Theorem 4 of §7.6 of Bosch–Lütkebohmert–Raynaud cited below.

**The representing scheme.** Let `W = affineChartWeilRestriction L L' Y`.
This is the Library's Weil restriction, glued from affine charts. Let
`ε₀ = affineChartWeilRestrictionCounit L L' Y`, a morphism
`(Over.pullback g).obj W ⟶ Y`. The Library's
`affineChartWeilRestrictionTestEquiv L L' Y hY T` is a bijection
`(T ⟶ W) ≃ ((Over.pullback g).obj T ⟶ Y)` whose underlying function is
`p ↦ (Over.pullback g).map p ≫ ε₀`. Call this bijectivity `h`.

**Group structure.** `F = Over.pullback g` is a monoidal functor between
cartesian monoidal categories, and `Y` carries the group law of `B'`. The
module `Langlands.CategoryTheory.CounitRepresentedGroupObject` gives, from
`h`, the following:

- the group object structure `grpObj F Y W ε₀ h` on `W`;
- its commutativity, `isCommMonObj`, because `B'` is commutative;
- `isMonHom`: `ε₀` is a monoid homomorphism from `F W`, with the group
  structure that `F` induces from `W`, to `Y`.

**Geometry.** `W.hom` is smooth by the instance
`affineChartWeilRestriction_smooth`. It is proper by
`affineChartWeilRestriction_isProper`, and `W.left` is connected by
`affineChartWeilRestriction_connectedSpace`; both come from the module
`AffineChartWeilRestrictionSeparableField`. The unit `η[W]` of the group
structure is a section of `W.hom` (`Over.w η[W]`). A connected scheme over a
field with a rational section is geometrically connected, by
`Langlands.AlgebraicGeometry.geometricallyConnected_of_connected_section`.
So `W.hom` is geometrically connected.

**Conclusion.** `R` is the abelian scheme with underlying group object
`W`, with this group structure, commutativity and the three geometric
properties. The underlying group object of `(baseChange g).obj R` is
`F.mapGrp` applied to that of `R`: the object `F W` with the induced group
structure. So `Grp.homMk ε₀` is a homomorphism of group objects, and
`ε = Additive.ofMul (Grp.homMk ε₀)` is a homomorphism of abelian schemes.
`(groupHom ε).hom.hom` is `ε₀` by definition, so the required bijectivity
is `h`.

## Provenance

The proof follows S. Bosch, W. Lütkebohmert and M. Raynaud,
*Néron models*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3) 21,
Springer, 1990, §7.6 (registered as
`bosch-lutkebohmert-raynaud-1990-neron-models`, SHA-256
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`; printed
page `p` is PDF page `p + 7`):

- the representability of `T ↦ Hom_{L'}(T ×_L L', B')`: definition before
  Lemma 1, printed p. 191, and Theorem 4, printed p. 194. Theorem 4 gives
  representability under the finite affine-neighborhood condition; in the
  Library these are the affine-chart construction and its test
  equivalence. Here that condition follows from the ample line bundle on
  `B'` supplied by `Langlands.GroupScheme.fieldAmpleExistence`.
- the group structure on the Weil restriction of a group scheme, printed
  p. 192: the module `CounitRepresentedGroupObject`.
- smoothness and properness, Proposition 5, printed pp. 195–196: the
  modules `AffineChartWeilRestrictionSmooth` and
  `AffineChartWeilRestrictionSeparableField`. The latter follows the book's
  reduction to a split extension, using the algebraic closure of `L` as the
  base change.

Geometric connectedness is not stated in the book. It comes from the same
splitting: over an algebraic closure the Weil restriction is a product of
geometrically connected schemes. The rational unit section then gives
geometric connectedness over `L`.
