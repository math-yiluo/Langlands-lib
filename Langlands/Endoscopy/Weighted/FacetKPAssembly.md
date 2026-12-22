# Assembling the one-field comparison

This module proves `facetKPPoint_of_pieces`: the comparison
`FacetKPPointStatement` of `Langlands.Endoscopy.Weighted.FacetKP` follows from
the four statements of that module, `FacetKPLatticeStatement`,
`KPAdjointCompatibleStatement`, `KPLatticePointStatement` and
`FixesRationalStatement`. It proves nothing about those four statements.

## Helper lemmas

- `genericAdjoint_inv_apply` and `genericAdjoint_apply_inv`: `Ad(g⁻¹)` and
  `Ad(g)` are inverse on `GenericLie 𝒪[F] G`, from `GenericLie.adjoint_mul`
  and `GenericLie.adjoint_one`.
- `mem_map_genericAdjoint`: `X ∈ Ad(g) M` exactly when `Ad(g⁻¹) X ∈ M`, for an
  `𝒪[F]`-submodule `M`.
- `genericEquiv_symm_smul`: the rational adjoint action `h • X` on
  `RationalLie.Space C.G` is the generic adjoint action under
  `GenericLie.equiv`; this holds by definition.

## Proof of `facetKPPoint_of_pieces`

Fix the hypotheses of `FacetKPPointStatement`. The lattice statement gives an
apartment point `x` and a rational point `g` with
`C.KPLatticeAt (𝔅.datum F C.G C.redG) hP v x g`; these are the point and the
lattice field of the required `KPPoint`. Write `y = g • apartmentMap x` and
`L` for `kpLieFiltration`. The adjoint compatibility statement gives `hL`, and
`lieFiltrationOnBuilding_smul_apartmentMap` with `mem_map_genericAdjoint`
rewrites the lattice property as: the extension of `X` lies in
`C.splitBound v d` exactly when `X ∈ 𝔤_{y,d}` (`lieFiltrationOnBuilding hL y d`).

For the fixer field, `FixesRationalStatement` rewrites `C.Fixes v h` as
height zero together with preservation of the rational split-bound lattices,
and `ValuationBuildingData.mem_compactStabilizer` with
`FixerTopology.valuationHeight_eq_zero_iff` rewrites membership in
`compactStabilizer y` as membership in `G(F)^1` together with `h • y = y`. The
height clauses agree, and it remains to show that `h` preserves the rational
lattices exactly when `h • y = y`.

- If `h` preserves them, then by the rewritten lattice property
  `Ad(h) 𝔤_{y,d} = 𝔤_{y,d}` for every rational `d`. Since
  `map_adjoint_lieFiltrationOnBuilding` identifies `Ad(h) 𝔤_{y,d}` with
  `𝔤_{h•y,d}`, the points `h • y` and `y` have the same lattices at all
  rational depths, and `KPLatticePointStatement` gives `h • y = y`.
- If `h • y = y`, then `map_adjoint_lieFiltrationOnBuilding` gives
  `Ad(h) 𝔤_{y,d} = 𝔤_{y,d}`, so `Ad(h) X ∈ 𝔤_{y,d}` exactly when
  `X ∈ 𝔤_{y,d}`, which is preservation of the rational lattices.
