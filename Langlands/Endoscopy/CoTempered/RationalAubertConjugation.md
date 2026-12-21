# Aubert duality under an inner change of chart

`Langlands.Endoscopy.CoTempered.RationalAubertConjugation` shows that the Aubert functor
of a rational realization does not depend, up to natural isomorphism, on an inner change
of the chart isomorphism. It then states the opposite-induction isomorphism of AGIKMS
Theorem B.2.3(5) (Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Appendix B, p. 159)
for parabolic subgroups that match the standard ones of the chart only after such a
change.

This is the situation of `ClassicalLevi.RationalData` in
`Langlands.Endoscopy.CoTempered.RationalRealization`. There the standard parabolic,
Levi and unipotent subgroups of a set `J` of simple roots correspond to the concrete
`P`, `L.M` and `L.U` through `D.conjugated x`, that is `y ↦ e(x y x⁻¹)` with
`e = D.equiv`.

## The change of chart

For a realization `D` (a rational chart `D.chart` and an isomorphism of topological
groups `e = D.equiv : D.chart.X ≃ₜ* G`) and a point `x` of the chart group:

- `D.conjugate x` is the realization with the same chart and the isomorphism
  `D.conjugated x`.
- `conjugated_apply` gives `D.conjugated x y = e (x * y * x⁻¹)`, by `rfl`.
  `conjugated_symm_apply` gives the inverse:
  `(D.conjugated x).symm g = e.symm (e x⁻¹ * g * (e x⁻¹)⁻¹)`.
- `aubertFunctorConjugateIso D x : (D.conjugate x).aubertFunctor ≅ D.aubertFunctor`.
  Both functors are "pull back to the chart, apply the chart's Aubert functor, pull
  back to `G`". The isomorphism compares the two pullbacks on each side by
  `RationalRealization.innerNatIso` (in `RationalMaximal`), whose components are the
  actions of `e(x⁻¹)` and of `x`.

## Theorem B.2.3(5) after the change of chart

Let `R : OppositeParabolicData (D.conjugate x)` (in
`RationalAubertOppositeInductionTransfer`): concrete parabolics `P = M ⋉ U` and
`P̄ = M ⋉ Ū` matched with the standard parabolic `P_K` and with the opposite parabolic
of a standard cocharacter `ζ` through `D.conjugated x`. Let `h` be the chart statement
`RationalAubertOppositeInductionStatement`. This file takes `h` as a hypothesis and
does not prove it.

- `conjugateOppositeInductionIso h`:

  ```
  (finiteLengthProperty R.M).ι ⋙ R.inductionFunctor ⋙ D.aubertFunctor ≅
    (finiteLengthProperty R.M).ι ⋙ R.leviAubertFunctor ⋙ R.oppositeInductionFunctor
  ```

  It is `aubertFunctorConjugateIso` whiskered by the induction, followed by
  `R.oppositeInductionIso h`. The Aubert functor of `G` here is that of `D` itself.
  The Levi Aubert functor `R.leviAubertFunctor` and the inductions are built from `R`.
- `conjugateOppositeInductionActionIso h`: the same isomorphism between the functors on
  the full finite-length categories, by `liftInductionIso`.
- `dualMap_conjugateOppositeInductionActionIso h f`: the compatibility with maps of
  inducing representations, of the form of the field `dualE` of `AubertPiece`, by
  `dualMap_inductionIso`.

## Provenance

The statement follows AGIKMS Theorem B.2.3(5) (p. 159). Independence of the chart up to
inner automorphisms is derived: inner automorphisms act on smooth representations
through the representation itself. The conjugated coordinates follow the Library's
choice of standard coordinates for the parabolic subgroups of Appendix B.3.
