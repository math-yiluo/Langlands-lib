# Čech cochains of a finite open cover in tuple coordinates

`Langlands.Cohomology.SiteCech.FiniteOpenCoverTerms` writes the Čech cochain
complex of a finite open cover of a topological space as the familiar complex
of products of sections over the intersections of tuples of members, with the
alternating-sum differential.

## Setting

`X` is a topological space, `U : Fin k → Opens X` a finite family and
`hU : ∀ x, ∃ i, x ∈ U i` says that it covers `X`; `R` is a commutative ring
(space and ring in one universe `u`).

## Main declarations

- `openTupleIntersection U n α`: the open `⋂ j, U (α j)` for a tuple
  `α : Fin (n + 1) → Fin k`.
- `finiteOpenCover U hU`: the cover as a Library `FiniteBasisCover` of the top
  open in the site of opens, and `finiteOpenCoverCechPresentation U hU` the
  presentation of each term of its Čech nerve as a finite coproduct of the
  representables of the tuple intersections (built from the Library
  `cechPresentationOfCones` with the intersections as limiting wide pullback
  cones).
- `finiteOpenCoverCochains U hU R`: the functor from sheaves of `R`-modules on
  `X` to cochain complexes given by the Library `cochainComplexFunctor` of the
  cover.
- `finiteOpenCoverCochainTermEquiv U hU R F n`: an `R`-linear equivalence from
  the degree-`n` cochains of `F` to the product of the sections of `F` over the
  intersections indexed by the presentation;
  `finiteOpenCoverCochainTermEquiv_map` shows that it commutes with maps of
  coefficient sheaves.
- `openTupleFace U hU n j i`: the inclusion of the intersection of a tuple into
  the intersection of the face omitting entry `j`, and
  `finiteOpenCoverCochainTermEquiv_d`: in these coordinates the differential is
  `∑ j, (-1)^j` times restriction along the face inclusions.
- `moduleFinite_finiteOpenCoverCochainTerm`: if the sections over all tuple
  intersections are finitely generated, so is each cochain module.
- `contractibleSpace_openTupleIntersection_vertexStars`: for the cover of a
  space by the open vertex stars of a Library `FiniteTriangulation`, every
  inhabited tuple intersection is contractible, being the common open star of
  the set of vertices in the tuple
  (`FiniteTriangulation.contractibleSpace_openStarIntersection`).

## Proof

Applying the free sheaf functor to the coproduct presentation of the nerve
(`CechPresentation.freeTermIso`) presents each chain term as a finite coproduct
of free sheaves on representables. Linear Hom out of a coproduct is the product
of the linear Homs, and Hom out of the free sheaf on a representable is the
module of sections (`freeRepresentableHomLinearEquiv`); this gives the term
equivalence, whose inverse assembles a family of sections by the coproduct
universal property. The Library formula `cechPresentationOfCones_free_inv_d`
expresses the free Čech differential as the signed sum of the free maps along
the tuple faces; naturality of the representing equivalence in the
representable (`freeRepresentableHomEquiv_naturality_left`) turns each summand
into a restriction of sections.
