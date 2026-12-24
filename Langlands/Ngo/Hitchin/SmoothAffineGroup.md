# Smooth affine commutative group schemes and their restrictions to discs

The module `Langlands.Ngo.Hitchin.SmoothAffineGroup` collects the finiteness, affineness and
smoothness facts that the comparison of the regular centralizer with the normalized fixed
torus needs in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.8.1, for the
predicates `CameralPicardDiscs` and `IsCameralDiscMap` (module
`Langlands.Ngo.Hitchin.CameralPicardDefect`). Each of them is a standard consequence of
base change and of results already in the Library; the module only assembles them.

## The predicate

`IsSmoothAffineGroup G`, for a commutative group scheme `G` over a scheme `Y`, states that
the structure morphism `G.toGrp.X.hom` is affine (`IsAffineHom`) and smooth (`Smooth`).
These are the first conditions of `CameralPicardDiscs` for the source and the target of
the comparison.

## Results

- `IsSmoothAffineGroup.baseChange h f`: the base change of a smooth affine commutative group
  scheme along any morphism `f : Y' ⟶ Y` is smooth and affine. Affine morphisms and smooth
  morphisms are stable under base change, and the structure morphism of
  `(CommGroupScheme.baseChange f).obj G` is the second projection of the pullback of
  `G.toGrp.X.hom` along `f`.
- `IsSmoothAffineGroup.isAffine`: over an affine base the total space is affine.
- `IsSmoothAffineGroup.baseChange_affine h f`: for an affine scheme `Y'`, the total space of
  the base change along `f : Y' ⟶ Y` is affine and its structure morphism is smooth. For a
  formal disc `d` with `f = d.map` (a `K[[t]]`-point of the curve family) these are the
  first two conditions of `IsCameralDiscMap`, for the source and for the target.
- `isSmoothAffineGroup_centralizer X a h`: the regular centralizer
  `centralizer X J a` (the pullback of `J` along the parameter `a`) is smooth and affine when
  `J` is.
- `GroupDilation.isSmoothAffineGroup_commGroup h E T hJ`: the line twist
  `h.commGroup E T` of a smooth affine commutative group scheme `J` is smooth and affine.
  The two instances on `(h.group E T).X.hom` in `Langlands.Ngo.Hitchin.LineTwistGroup` give
  this. With the previous result it covers the regular centralizer of the line-twisted group
  pulled back along a parameter of the twisted base.
- `isUnit_natCast_of_over p hn`: a natural number invertible in a commutative ring `R` is
  invertible in the global sections of any scheme `S` with a morphism `p : S ⟶ Spec R`;
  the image of a unit under the ring map `R ≅ Γ(Spec R, ⊤) → Γ(S, ⊤)` is a unit.
- `PowerCoordinates.isSmoothAffineGroup_fixedGroup U Q a hJ hn`: let `J` be smooth and
  affine over `S`, let `U` present `K` as a power of `J` and `Q` present `V` as a power of
  `K` indexed by a finite group `G`, and let `a` be an action of `G` on `K`. If the order of
  `G` is invertible on `S`, the fixed group `Q.fixedGroup a` is smooth and affine. The powers
  `K` and `V` are smooth and affine by `PowerCoordinates.affine` and
  `PowerCoordinates.smooth`; then `PowerCoordinates.fixed_affine` gives affineness (`V` is
  separated, being affine over `S`) and `PowerCoordinates.fixedGroup_smooth` gives
  smoothness, which uses the invertibility of the order of `G`. Applied with `J` a group with
  a `UnitRestriction` along the projection of a marked component (a Weil restriction of the
  multiplicative group), `G = L.2` and `a = SplitComponent.fixedAction δ E U b`, this gives
  the condition for the fixed torus $J^\flat$ that appears in
  `SplitComponent.isIso_regular_of_chartMap`.
- `Local.cameralAlgebra_finite a`: for an arc
  `a : toralInvariants K P →ₐ[K] PowerSeries K`, the cameral algebra
  `PowerSeries K ⊗[toralInvariants K P] toralAlgebra K X` is a finite module over
  `PowerSeries K`. It is the base change of `toralAlgebra_finite` (the toral algebra is
  finite over the Weyl invariants, by integrality over the invariants of a finite group),
  and it needs the character lattice `X` to be free of finite rank and the Weyl group to be
  finite.
