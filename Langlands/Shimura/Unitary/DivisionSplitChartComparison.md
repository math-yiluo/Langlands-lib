# Independence of the split chart in local constituent transfer

At a finite place `p`, two matrix charts `s` and `t` of the completed algebra
induce group isomorphisms `divisionSplitChart p s` and `divisionSplitChart p t`
to the same split general linear group. This comparison accounts for the choice
of matrix identification at split places in Badulescu, *Global Jacquet–Langlands
correspondence, multiplicity one and classification of automorphic
representations* (2008), Theorem 5.1(a) and its proof for `n = 1`, printed
pp. 417–418.

`exists_conj_divisionSplitChart` applies the matrix form of Skolem–Noether
(`Langlands.MatrixAlgebra.exists_unit_conj_of_charts`) to obtain a matrix unit
`U` with `t(b) = U s(b) U⁻¹` for every element `b` of the completed algebra.
Under `GeneralLinear.affinePointsEquiv`, the maps on group points are the
corresponding maps on units. Pulling `U` back gives a local point `h` that
conjugates the map from `s` into the map from `t`.

`divisionSplitChartPullbackEquiv` uses the action of `h⁻¹` in a split-group
representation to intertwine its pullback along `t` with its pullback along `s`.
The action of `h` is inverse to this linear map. Consequently
`isSplitConstituentTransfer_of_one_chart` upgrades an agreement through one
chart at each place outside a finite set to `IsSplitConstituentTransfer`.
The same split-side constituent witnesses agreement through any other chart by
composition of intertwiners.
