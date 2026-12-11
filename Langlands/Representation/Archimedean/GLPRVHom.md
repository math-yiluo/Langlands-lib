# Maps commuting with `𝔫⁺` as vectors of `Hom(Q, C)`

`Langlands/Representation/Archimedean/GLPRVHom.lean` works with a module `Q` satisfying
`IsLowestCyclic ξ k g` and a `ℂ`-linear map `L : Q → C` that commutes with the strictly upper
triangular matrix units.

## Results

- `IsLowestCyclic.eq_zero_of_upEquivariant`: such a map that vanishes at `g` vanishes. The words
  in the `E_pq` with `p < q` commute with it (`upEquivariant_W`), and `Q` is spanned by the
  vectors `E^β g`.
- `IsLowestCyclic.weight_shift`: if `L g` has weight `ν`, then
  `E_rr L(x) - L(E_rr x) = (ν_r - ξ_r) L(x)`. The defect map commutes with `𝔫⁺`, since
  `[E_rr, E_pq]` is a multiple of `E_pq` (`eU_diag_mul`), and it vanishes at `g`.
- `homRepθ Q C` is the representation `Y ↦ (ψ ↦ θ(Y) ψ - ψ θ(Y))` on `Hom(Q, C)`, built from the
  Library's `BGChase.homLie` and the involution `thetaLie`.
- `homθ_lower`, `IsLowestCyclic.homθ_isWt`: in `RepMod (homRepθ Q C)`, the vector `L` is killed
  by the strictly lower triangular matrix units and has weight `(ν - ξ) ∘ rev`.
