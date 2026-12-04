# Local charts of a central division algebra at its division and split places

These lemmas supply the division-place chart and the local transfer relations
`IsDivisionLocalTransfer` and `IsSplitLocalTransfer` for a central algebra over a
number field. They are used by `HarrisClozelGlobalJLStatement` and by the global
transfer `HasGlobalTransfer`. The local existence input is the bijection in
`JacquetLanglandsCharZeroStatement`.

`completedAlgebra_isCentral` proves that scalar extension of a central `E`-algebra to
`E_v` is central. A central element commutes with `1 ⊗ A`. The centralizer of that image
is the image of `E_v ⊗_E Z(A)` by
`Subalgebra.centralizer_range_includeRight_eq_center_tensorProduct`. Tensor-product
induction shows this image lies in the scalars since `Z(A) = E`.

`completedDivisionRing` equips the completed algebra with a division ring structure.
Flatness over `E` gives an injection of `A` into the scalar extension, so the extension
is nontrivial. At a division place the predicate `IsDivisionAt` supplies an inverse for
each nonzero element.

`exists_completionJacquetLanglandsPair` applies local Jacquet–Langlands to the action
on a presented local component. The equality `FiniteAdelicGL.localGL_topology_eq`
identifies the group topologies used for square-integrability on the two sides. The
square-integrability hypothesis then gives essential square-integrability with twist
exponent zero.

`isDivisionLocalTransfer_of_equiv` transports the local pair along an intertwining
equivalence from the partner in the chart to the given constituent on the actual
local points. Precomposing the intertwining equation with the inverse chart gives
the equivalence required by `IsJacquetLanglandsPair.of_equiv`.

The square-integrability predicate is carried to the matrix completion by
the equality of its topology with the canonical local topology. For a
supercuspidal class, choose a representative in the Jacquet-vanishing full
subcategory and use its equivalence with the actual realization. This
transports the vanishing to the completion representation.

`completionJacquetLanglandsPair_right` gives irreducibility and admissibility
of the division partner. `completionJacquetLanglandsPair_of_equiv_left`
transports the relation along an equivalence of the split representations.
At a split finite place, `isSplitLocalTransfer_of_equiv` composes the
presented equivalence with the spectral equivalence in the matrix chart.
