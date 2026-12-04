# Extension of scalars in the Čech cochains of a finite open cover

`Langlands.Cohomology.SiteCech.FiniteOpenCoverScalars` describes the Čech
cochains of a finite open cover after extension of scalars along a ring map, in
the tuple coordinates of `Langlands.Cohomology.SiteCech.FiniteOpenCoverTerms`,
and compares the extended complexes of two coefficient sheaves over possibly
different rings.

## Setting

`X` is a topological space covered by `U : Fin k → Opens X` (`hU`). For a ring
map `f : R →+* S` and a sheaf `L` of `R`-modules, the extended complex is the
image of `(finiteOpenCoverCochains U hU R).obj L` under the termwise functor of
`ModuleCat.extendScalars f`. The intersections are indexed by the presentation
`finiteOpenCoverCechPresentation U hU`.

## Main declarations

- `finiteOpenCoverScalarCoordinates U hU f L n`: an `S`-linear equivalence from
  the degree-`n` term of the extended complex to the product over the
  intersections of the extensions of the section modules of `L`;
  `finiteOpenCoverScalarCoordinates_tmul` computes it on pure tensors.
- `finiteOpenCoverScalarCoordinates_d`: in these coordinates the extended
  differential is `∑ j, (-1)^j` times the extended restriction maps along the
  tuple face inclusions `openTupleFace`.
- `finiteOpenCoverScalarCochainIso U hU f g L N e he`: for ring maps
  `f : R →+* S` and `g : K →+* S`, sheaves `L` and `N` of `R`- and `K`-modules,
  and `S`-linear equivalences `e n j` between the extended section modules of
  `L` and `N` over every tuple intersection that commute with the extended
  restriction maps along the face inclusions (`he`), an isomorphism of the two
  extended cochain complexes.

## Proof

Extension of scalars is the tensor product with `S` (viewed as an `R`-module
through `f`), which commutes with the finite products of the term
equivalence (`LinearEquiv.baseChange` followed by `TensorProduct.piRight`).
The differential formula holds on pure tensors by the integral formula
`finiteOpenCoverCochainTermEquiv_d`, since `s ⊗ -` is additive and commutes with
integer multiples, and extends to all tensors by additivity. Given the family
`e`, the degreewise equivalences are the coordinates of `L`, then `e` on every
coordinate, then the inverse coordinates of `N`; the differential formulas on
both sides and `he` show that they commute with the differentials.
