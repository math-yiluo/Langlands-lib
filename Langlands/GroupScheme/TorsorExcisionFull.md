# Restriction to an elementary Nisnevich square is fully faithful

Internal step towards `Langlands.GroupScheme.FppfTorsor.EtaleExcisionStatement`. The square
`s : Square i j` is the hypothesis bundle of that statement, recorded in
`Langlands.GroupScheme.TorsorExcisionCover`. It consists of `i : K ⟶ U` and `j : K ⟶ D` in
`Over S`, where `U.hom` is an open immersion and `D.hom` is étale. The square of underlying
schemes is cartesian. The base change of `D.hom` to the reduced closed complement of `U` is an
isomorphism. For any group scheme `G` over `S`, restriction is fully faithful.

- `faithful G s : (restrictPatch G i j).Faithful`
- `full G s : (restrictPatch G i j).Full`

These are the unique gluing of compatible arrows mentioned on the page of the statement. No
hypothesis on `G` is needed. The declarations are in the namespace
`Langlands.GroupScheme.FppfTorsor.Excision`.

## Gluing for the square

`Square.hom_ext` and `Square.exists_glue` specialise `NisnevichSquare.hom_ext` and
`NisnevichSquare.exists_glue` from `Langlands.AlgebraicGeometry.NisnevichSquareGluing`. They
take `u = U.hom`, `d = D.hom`, and for `z` the closed immersion of the reduced complement of
the image of `U.hom`. `covered_compl` verifies the covering hypothesis since a point outside the image
of `U.hom` lies in the support of the vanishing ideal of the complement
(`Scheme.IdealSheafData.range_subschemeι`, `Scheme.IdealSheafData.coe_support_vanishingIdeal`).

## Torsor lemmas

- `pullbackFunctor_map_fst` shows that restricting a morphism of torsors along `b` commutes with the
  first projections of the fibre products.
- `pullback_iso_snd` and `pullback_iso_fst_hom` show that a morphism `φ` between restrictions along `b`
  lies over the base of the restriction. Its composite with the first projection lies over `S`.
- In `pullbackPointsEquiv_transport` and `equivariant_over`, let `c : P.X ⟶ P'.X` be a morphism
  over `S` with the same first projection as a morphism of torsors
  `φ : P.pullback b ⟶ P'.pullback b`. Then `c` respects the action on points of the form
  `(Over.map b).obj Z`. The proof transports the action through
  `FppfTorsor.pullbackPointsEquiv` and `pullbackPointsEquiv_smul`, and uses the equivariance
  of `φ`.
- `equivariant_of_pieces` shows that a morphism `c : P.X ⟶ P'.X` over `S` that restricts over `U` and
  over `D` to morphisms of torsors is equivariant. For a test object `Z` the two sides of
  the equivariance equation are compared with `Square.hom_ext` on `Z`. The restriction to
  `Z ×_S U` is the map `restrictTestMap` from `(Over.map U.hom).obj (restrictTest U.hom Z)`.
  There `equivariant_over` applies. The restriction to `Z ×_S D` is handled the same way.
- `restrictPatch_e_fst` shows that the overlap identification `e` of `restrictPatch G i j` commutes with
  the projections to `P.X`. This follows from `restrictPatch_e_comparison` and
  `FppfTorsor.pullbackComparison_hom_fst`.

## Gluing a morphism of patches

Let `a` be a morphism from `(restrictPatch G i j).obj P` to `(restrictPatch G i j).obj P'`,
with components `a.f` over `U` and `a.g` over `D`.

- `overlap_compat` shows that the composites of `a.f` and `a.g` with the projections to `P'.X` agree on
  `(P ×_S U) ×_P (P ×_S D)`. A point of this fibre product determines a point of `K`, because
  the square is cartesian (`IsPullback.lift`). It therefore determines a point `ν` of the
  restriction of `P ×_S U` to `K`. The overlap identification sends `ν` to the corresponding
  point of the restriction of `P ×_S D`, by `restrictPatch_e_fst` and the fact that `e` lies
  over `K`. The compatibility `a.comm`, composed with the projections, finishes the proof
  (`reindex_map_projection`).
- `exists_glue_left` and `glueMap` use `Square.exists_glue` to obtain a morphism of schemes over `S`
  from `P.X` to `P'.X` that restricts to `a.f` and `a.g` (`glueMap_fst_U`, `glueMap_fst_D`).
- `glueMap_comp_inv` shows that the map glued from `inv a` is inverse to `glueMap s a`. This is checked
  with `Square.hom_ext`.
- `glueHom` is the resulting morphism of torsors. Its equivariance is `equivariant_of_pieces`.
  `map_glueHom` says that `restrictPatch G i j` sends it to `a`.

`full` follows from `map_glueHom`. `faithful` follows from `Square.hom_ext` and
`pullbackFunctor_map_fst`, which together show that the restrictions to `U` and `D`
determine a morphism of torsors.
