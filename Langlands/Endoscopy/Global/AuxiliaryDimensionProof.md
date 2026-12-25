# The auxiliary group has the derived dimension of `G'`

`Langlands.Endoscopy.Global.Realization.QuasiSplitAuxiliary.derivedDimension_eq` proves
`Langlands.Endoscopy.Global.Realization.QuasiSplitAuxiliary.DerivedDimensionStatement`. That
statement is the second of the two statements of `Langlands.Endoscopy.Global.AuxiliaryInduction`.
For every number field `F`, setting `S : Setting F`, datum `D : S.Datum`, realization
`R : Realization D`, auxiliary datum `A : R.QuasiSplitAuxiliary` and component index `i` of
`A.H`:

`(A.H.component i).derivedDimension = R.group.derivedDimension`.

Here `Component.derivedDimension` is the dimension `Lie.dimension` of the Lie algebra of the
derived subgroup `C.der` of a component `C`.

## Mathematical content

This is the isogeny step of Arthur's induction on $\dim G_{\rm der}$ (*A stable trace formula
I*), explained in the companion of `Langlands.Endoscopy.Global.AuxiliaryInduction`. The
auxiliary group $\widetilde G'$ maps onto $G'$ with central torus kernel $\widetilde C'$. So
the derived groups $\widetilde G'_{\rm der}\to G'_{\rm der}$ are isogenous and have the same
dimension.

## Implemented proof

The module proves two general facts about components (`Langlands.Stabilization.Geometric.Component`)
over a number field, and then the statement.

* `Component.derivedDimension_eq_of_iso`: an isomorphism `e : C.G ≅ C'.G` gives
  `C.derivedDimension = C'.derivedDimension`. `IsDerivedSubgroup.mapIso` turns `e` into an
  isomorphism `C.der ≅ C'.der` of the derived subgroups. `Lie.dimension_eq_of_iso` then gives
  equal Lie dimensions.
* `Component.derivedDimension_eq_of_centralQuotient`: suppose `q : C.G ⟶ C'.G` is an fppf
  quotient of `C.G` by the range of a central homomorphism `z : Z ⟶ C.G`
  (`RelativeRoot.IsFppfQuotient (SubgroupFunctor.range z) q` and `IsCentral z`). Then
  `C.derivedDimension = C'.derivedDimension`. The first two clauses of `IsFppfQuotient` make
  `q` flat and surjective. `RelativeRoot.IsFppfQuotient.mem_center_of_comp_eq_one` shows that
  every point killed by `q` is central. Both components are connected reductive (field
  `Component.reductive`). So `IsDerivedSubgroup.lieDimension_eq_of_central_quotient` of
  `Langlands.GroupScheme.Derived.CentralQuotientDimension` applies to the derived subgroups
  `C.derived` and `C'.derived`.

For the statement, write `E := A.extension`, a `GlobalCentralExtension A.H A.base`. Its
component map `E.map i` goes from `(A.H.component i).G` to
`(A.base.component (E.index i)).G`. It is an fppf quotient (`E.quotient i`) by the range of
`E.kernel.embed i`, which is central (`E.kernel.central i`). So the second fact gives
`(A.H.component i).derivedDimension = (A.base.component (E.index i)).derivedDimension`.
The field `A.baseIso` is an isomorphism `(A.base.component (E.index i)).G ≅ R.group.G`, and
the first fact finishes the proof.
