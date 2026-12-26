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

The proof of `componentDimension` takes a frame of the auxiliary K-family.
Over the algebraic closure `ψsc` identifies the simply connected covers. The
maps from those covers to the derived groups are isomorphisms by `simplyConnected`.
Composing their base changes with the frame isomorphism identifies the two
geometric derived groups. Their Lie dimensions agree by `Lie.dimension_eq_of_iso`,
and `TorusExistence.finrank_lieKernel_baseChange` gives the equality over the
original field.

It therefore suffices to compute the dimension at `A.index`. There
`A.extension.quotient` and `A.extension.kernel.central` give the central
quotient in the second fact. The first fact applies to `A.imageIso`, which
identifies its base component with `R.group`.
