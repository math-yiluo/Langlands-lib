# Direct images of lisse Weil sheaves on a geometrically connected curve

Module `Langlands.Correspondence.Laumon.BoundaryLisseExtension`, namespace
`Langlands.Henniart.Laumon`. Let `C` be a smooth, geometrically connected, integral curve over a
finite field `K`, `ℓ` a prime invertible in `K`, `j : U ⟶ C` a nonempty quasi-compact open and
`F` a lisse Weil sheaf on `U`. Lisse sheaves on `U` correspond to continuous representations of
its fundamental group (SGA 4½, *Rapport*, 2.3–2.4, pp. 82–83). At a closed point `x ∉ U` the
geometric stalk of `j_* F` is the space of inertia invariants of the generic geometric stalk of
`F` at `x`. Here this identification comes from weil-conjectures' computation of the stalk of
`j_* F` on a strictly henselian neighbourhood of `x`, compared with the fundamental representation
attached to the Weil sheaf `F` (`nonempty_equiv_stalk_directImage_boundaryStalk_of_fundamentalRep`
below). So the stalk has dimension at most the rank of `F`, with equality exactly when the inertia
at `x` acts trivially, in which case `F` extends to a lisse sheaf on `U ∪ {x}`. weil-conjectures proves both facts in its Weil group framework
(`EtaleCohomology/Purity/RealSheaves`, `WeilSheaf/LisseExtension.lean`), each for some
equivalence between lisse Weil sheaves on `U` and lisse representations of the Weil group
`W(U)`. This module proves them for one and the same equivalence and deduces the rank statement
`finrank_stalk_directImage_le_of_isLisse`.

Notation: `boundaryOpen j z` is the open `U ∪ {z}` of `C` and `toBoundaryOpen j z` the open
immersion `U ⟶ U ∪ {z}` (weil-conjectures, `RealSheaves/BoundaryInertia.lean` and
`BoundaryConstruction.lean`); `boundaryDatum … .boundaryStalk l ρ z` is the subspace of vectors
of a representation `ρ` of `W(U)` fixed by the inertia group at a boundary point `z`.

## One equivalence

Fix a geometric point `sU` of `U`, fundamental groups `GU` of `U` at `sU` and `GC` of `C` at a
geometric point `sC` with an isomorphism `τ` of fibre functors `fiber (sU ≫ j) ≅ fiber sC`, a
base point datum `B₀` and a lift `ξ` of the generic geometric point to the universal cover, and
an equivalence `e` of lisse Weil sheaves on `U` with lisse representations of the Weil group
`ofFundamentalGroup (U ↘ Spec K) sU GU` which is compatible (`hf`) with the fundamental
representation of the universal lisse monodromy at the base point `BasePointData.ofLift … ξ`.

- `nonempty_equiv_stalk_directImage_boundaryStalk_of_fundamentalRep`: for lisse `F`, a boundary
  point `z` and a closed point `x` at `z`, the stalk `(j_* F)_x` is isomorphic to the inertia
  invariants at `z` of `e(F)`. By `exists_boundaryNeighbourhood_conj` there is a strictly
  henselian neighbourhood of `x` for a conjugate `γ I_z γ⁻¹` of the inertia group, and
  `exists_linearMap_stalk_directImage_fundamentalRep_conj` embeds `(j_* F)_x` in the fundamental
  representation with image the `γ I_z γ⁻¹`-invariants; transporting along `f` and conjugating
  by `γ` (`Representation.exists_linearEquiv_invariants_of_conj`) gives the `I_z`-invariants of
  `e(F)`.
- `exists_isLisse_upperStar_iso_boundaryOpen_of_rep_eq_self`: a lisse `F` whose monodromy at a
  geometric point `t` fixes every loop that becomes trivial in `U ∪ {z}` is the restriction of a
  lisse Weil sheaf `G` on `U ∪ {z}` (weil-conjectures'
  `WeilSheaf.exists_isLisse_upperStar_iso_of_rep_eq_self`, applied to the open immersion
  `toBoundaryOpen j z`, after checking that `U ∪ {z}` is again a smooth, geometrically connected,
  irreducible and quasi-compact curve and that `U` is dense in it).
- `exists_isLisse_upperStar_iso_of_boundaryStalk_eq_top`: if the inertia invariants of `e(F)` at
  `z` are everything, then `F` extends to a lisse Weil sheaf on `U ∪ {z}`. Inertia then acts
  trivially, so `e(F)` is trivial on the local kernel `weilLocalKernel … z`
  (`apply_eq_self_of_mem_weilLocalKernel`); a loop at the base point that becomes trivial in
  `U ∪ {z}` lies in that kernel (`BasePointData.geomAut_mem_fixingSubgroup`), and the
  compatibility `hf` transports triviality to the monodromy of `F`, so the previous item applies.
- `exists_equivalence_isLisse_boundaryStalk_extension`: there is an equivalence `e` with all
  three properties: stalks of `F` at closed points of `U` are isomorphic to the space of `e(F)`,
  boundary stalks of `j_* F` are the inertia invariants of `e(F)`, and full invariants give an
  extension over the boundary point. The equivalence and its compatibility come from
  `exists_equivalence_isLisse_of_lisseMonodromy` with the universal lisse monodromy of the
  geometric fibre, at a base point lifted from the generic geometric point
  (`exists_comp_eq_of_weaklyEtale_of_surjective`).

## The rank statement

- `finrank_stalk_directImage_le_of_isLisse`: let `C` be a smooth, geometrically connected,
  integral curve over `K`, `j : U ⟶ C` a nonempty quasi-compact open and `F` lisse on `U`. For a
  closed point `y` of `U` and a closed point `x` of `C` outside `U`,
  `dim (j_* F)_x ≤ dim F_y`, and if equality holds there are a lisse Weil sheaf `G` on
  `U ∪ {x}` and an isomorphism `(toBoundaryOpen j x)^* G ≅ F`. Proof: `U` is again a smooth,
  separated, quasi-compact, geometrically connected curve; choose fundamental groups at the
  geometric point over `y` and its image in `C` (`exists_isFundamentalGroup`) and apply
  `exists_equivalence_isLisse_boundaryStalk_extension` with `τ` the identity. Then
  `F_y ≅ e(F)` and `(j_* F)_x` is isomorphic to a subspace of `e(F)`, which is all of `e(F)` when
  the dimensions agree (`Submodule.eq_top_of_finrank_eq`).
