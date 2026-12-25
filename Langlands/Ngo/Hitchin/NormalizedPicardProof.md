# The premise applied to the normalized fixed torus

`normalizedProperNeutralAtStabilizer` proves
`NormalizedProperNeutralAtStabilizerStatement`, which is stated in the module
`Langlands.Ngo.Hitchin.NormalizedPicardStabilizer` (Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §4.8). The statement assumes
`NormalizedPicardPremise` and asks for its conclusion for the fixed torus
\(J^\flat\) = `Q.fixedGroup (A.fixedAction δ E U b)` of the marked component of
a split cameral cover over a geometric point. The proof checks the hypotheses
of the premise that the statement does not assume, and then applies the
premise. It does not prove the premise itself.

## Auxiliary lemma

`isUnit_natCast_top` shows the following. If a natural number \(n\) is a unit
in a field \(k\), then it is a unit in \(\Gamma(Y,\mathcal O_Y)\) for every
scheme \(Y\) over \(k\). The unit is carried to \(\Gamma(\operatorname{Spec} k,
\top)\) by the inverse of `Scheme.ΓSpecIso`, and from there by the ring map
`Y.hom.appTop`. Ring maps send units to units and \(n\) to \(n\).

## The proof

* The fibre curve \(Y\) = `Over.mk (projection X (Over.mk s))` has structure
  map `pullback.fst s X.hom`. It is therefore smooth of relative dimension one,
  proper and geometrically connected, by base change from the corresponding
  instances on `X.hom`.
* `PowerCoordinates.affine` and `PowerCoordinates.smooth`, applied to
  `U : PowerCoordinates J K I`, make \(K\) affine and smooth over \(Y\), since
  \(J\) is.
* The order of `L.2` is a unit in \(k\). By `isUnit_natCast_top` it is a unit
  in the global sections of \(Y\). Then `PowerCoordinates.fixedGroup_smooth`
  shows that \(J^\flat\) is smooth; it uses \(K\) affine and smooth and \(V\)
  locally of finite type. `PowerCoordinates.fixed_affine` shows that
  \(J^\flat\) is affine, since \(K\) is affine and \(V\) is separated.
* The premise is applied at the universe levels `u, d, u, max e u w`. Its data
  are the cover `A.projection.left` with the hypothesis `CurveProperties`,
  `E`, `U`, `b`, the deck action `A.deck` of `L.2`, the representation
  `(cameralRepresentation δ).comp L.2.subtype` on cocharacters, and `Q`.
  `SplitComponent.fixedAction` is by definition `E.inducedAction A.deck U b`
  of this representation, so the premise's fixed group is \(J^\flat\). The
  remaining arguments are the order hypothesis, the affineness and smoothness
  just proved, and the hypothesis `FiniteEtaleSections`.
