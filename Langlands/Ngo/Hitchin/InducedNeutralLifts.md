# Geometric lifting of bundles along the two neutral norm presentations

`Langlands.Ngo.Hitchin.InducedNeutralLiftsStatement.{u, v, w, e}` is a proposition. This
module states it and does not prove it.

## The statement

The hypotheses are those of `InducedReductionAtlasArbitraryOrderStatement` (module
`Langlands.Ngo.Hitchin.InducedReductionAtlasArbitraryOrder`), unchanged.

* `X` is a smooth proper geometrically connected curve over an algebraically closed field
  `k`.
* `p : Z ⟶ X.left` is a cover with `ComponentDeck.CurveProperties p X.hom`.
* `J` is a smooth affine commutative group with geometrically connected fibres and
  `E : UnitRestriction p J`.
* A finite group `G` acts on the cover through `σ`.
* `D : PowerCoordinates J K I` presents `K` as `J ^ I`, and `b` is a basis indexed by `I`
  of a lattice `N` with a representation `ρ` of `G`.
* `Q : PowerCoordinates K W G` presents `W` as `K ^ G`.
* `O` is a nonempty open of `X.left` over which `p` is étale and `G` acts simply
  transitively on the geometric fibres of `p`.
* `A : Q.NeutralNorm (E.inducedAction σ D b ρ)` gives the smooth fppf quotients
  `A.norm : K ⟶ A.fixed.group` onto the neutral fixed group and
  `A.diff : W ⟶ A.kernel.group` onto the neutral norm kernel.

The conclusion holds for every algebraically closed field `Ω : Type u` and every
`c : Spec Ω ⟶ Spec k`, with bundles on the base change `X_Ω` (`Bun X _ (Over.mk c)`):

* every `A.fixed.group`-torsor `R` on `X_Ω` admits a `K`-torsor `P` on `X_Ω` and a map
  `FppfTorsor.Along` from `P` to `R`, equivariant along the pull back of `A.norm`;
* every `A.kernel.group`-torsor `R` on `X_Ω` admits a `W`-torsor `P` on `X_Ω` and a map
  `FppfTorsor.Along` from `P` to `R`, equivariant along the pull back of `A.diff`.

## Mathematical justification (sketch)

The two assertions isolate the geometric lifting property required of the charts
in `InducedReductionAtlasArbitraryOrderStatement`. To see why it is necessary,
base change the data to `Ω`. The curve and cover hypotheses persist under this
extension of algebraically closed fields, and the pulled-back presentations use
the same norm and differences after base change. Given the two charts over `Ω`,
`ReductionAtlas.lift` (module `Langlands.Ngo.Hitchin.ReductionAtlas`) applied to
each chart gives a source torsor with an equivariant map to any prescribed
target torsor. This explains the formulation of the two lifting assertions.

For an independent approach, let `C` be the kernel of the relevant smooth
surjection on `X_Ω`. The connecting map in fppf cohomology sends the class of
a target torsor to its obstruction in `H²(X_Ω, C)`. The two maps have different
kernels, so the obstruction must be treated for each of them. For a related
use of `H²` in proving right exactness for connected Néron models, see Ngô,
*Fibration de Hitchin et endoscopie*, Lemma 6.6 (arXiv:math/0406599v4, pp. 30–32).
This module states the lifting assertions and gives no proof of vanishing.

## Use

This is a derived step towards `InducedReductionAtlasArbitraryOrderStatement`. It supplies
the geometric lifting hypothesis of `ExtensionPresentationStatement` (module
`Langlands.Ngo.Hitchin.ExtensionPresentation`) for `A.norm` and for `A.diff`.
