# Chambers through a vertex of a rank-one building

Module `Langlands.Geometry.Building.RankOneVertexChamberCount`, namespace
`Langlands.Geometry.Building.ParahoricBuildingData`.

This module assembles `TitsChamberCount`, `RankOneVertexParabolic` and `RankOneIwahoriIndex`
into a count of the chambers through a vertex of a rank-one building, in terms of the
filtration of one root group. For the quasi-split `SU_3` this gives the numbers `q³ + 1` and
`q + 1` of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, §3.2(f), once the indices of
Lemma 3.2.5 are known. The module states no target proposition.

- `affineRootGroup_add_const_eq_plus`: let `ψ` have derivative `α` and `c > 0`, and suppose the
  filtration of `U_α(F)` has no jump at `ψ + r` for `0 < r < c`, that is
  `U_{ψ+r} ≤ U_{(ψ+r)+}`. Then `U_{ψ+c} = U_{ψ+}`. Proof: in terms of values at a point `x`
  (`mem_affineRootGroup_iff`, `mem_affineRootGroupPlus_iff`), suppose an element of `U_{ψ+}` has
  value `v` with `ψ(x) < v < ψ(x) + c`. It lies in `U_{ψ+r}` for `r = v − ψ(x)` but not in
  `U_{(ψ+r)+}`, a contradiction.
- `exists_isGenericCocharacter_pos`: for a relative root `a` there is a generic cocharacter `ν`
  (`IsGenericCocharacter`) with `⟨a, ν⟩ > 0`. Start from any generic cocharacter of the split
  torus (`IsSplitTorus.exists_genericCocharacter`) and replace it by its negative if needed.
- `ncard_chambers_apartment_vertex_eq`: let `P` satisfy the apartment axioms, KP Axiom 4.1.9
  (`HasTitsSystem`) and KP Axiom 4.1.16 (`HasIwahoriDecomposition`). Let the relative roots be
  `{a, -a, 2a, -2a}`, and let `T` be a rank-one chart of the affine roots with
  `rootForm a (z -ᵥ z') = c (coord z − coord z')` for some `c > 0`. Let `x` have integral
  coordinate `n` and `ψ` have derivative `a` with `ψ(x) = 0`. Suppose `[U_ψ : U_{ψ+}]` is
  finite and the filtration of `U_a(F)` has no jump at `ψ + r` for `0 < r < c`. Then the
  number of chambers `C` with `apartmentMap x ∈ buildingFacetClosure C` is

  ```text
  [U_ψ : U_{ψ+}] + 1.
  ```

  Proof:
  1. Take the Tits system at `Ca = (n, n + 1)` and the element `m` of
     `ncard_chambers_apartment_vertex`. The count is `[I : I ∩ m I m⁻¹] + 1`.
  2. `m · Ca = (n − 1, n)` (`smul_eq_left_neighbor`). So `m I m⁻¹` is the Iwahori subgroup of
     `Ca'`, and the index is computed in `G(F)` (`Subgroup.relIndex_map_map_of_injective`,
     `map_zeroStabilizerIn`).
  3. `relIndex_zeroStabilizer_left_neighbor` turns it into `[U_ψ : U_{ψ+c}]`, and
     `affineRootGroup_add_const_eq_plus` gives `U_{ψ+c} = U_{ψ+}`.
  4. Finiteness of the index makes the count formula of step 1 applicable.
