# Lifting sections over a union of cubes

Module `Langlands.Analysis.SeveralComplex.CartanCube.Exhaustion`, namespace
`Langlands.Analysis.SeveralComplex.CartanCube`.

Throughout, the coordinate type `σ` is finite (`[Fintype σ]`).

## Results

- `exists_lift_of_exhaustion` (**lifting of sections over a union of cubes**). Assume
  `OkaProperty (stdHol (σ → ℂ))`. Let `Y ⊆ σ → ℂ` be open and `C : ℕ → Cube σ` cubes with
  `(C m).toSet ⊆ interior (C (m+1)).toSet` and `(C m).toSet ⊆ Y` for all `m`, such that every
  point of `Y` lies in some `C m`. Let `p : G.Hom F` be a morphism of sheaves of
  `stdHol (σ → ℂ)`-modules that are coherent over `Y`, and assume `p` is locally surjective
  over `Y` (`LocSurj`). Then every section `t` of `F` over `Y` is `p s` for a section `s` of `G`
  over `Y`.

## Proofs

The classical route through Theorems A' and B on cubes (H. Cartan, Séminaire Cartan 1951/52,
exposé XIX, §§4–5, pp. 19-11–19-15, where degree-one cochains are corrected by approximation along
an exhaustion; Gunning–Rossi, *Analytic functions of several complex variables*, §VIII.A),
arranged so that no theorem on the closedness of submodules of holomorphic sections is needed.
In place of Cartan's limit of sections in a seminorm topology, the proof sums holomorphic
coefficient vectors against exactly compatible generators.
The kernel `N` of `p` is coherent (`coherent_ker`), and `cube_engine` gives Theorems A' and B
for `G`, `F` and `N` near every cube `C m`.

1. Choose generators `ν m` of `N` near `C (m+1)` and transition matrices `a m`, holomorphic near
   `C (m+1)`, with `ν (m+1) = ν m · a m` near `C (m+1)` (Theorem B for `N`, in the form
   `HasSyz.tuple`). The products `transProd k a j m = a j ⋯ a (m-1)` (for `j ≤ m`) are exactly
   compatible: `a j · transProd k a (j+1) m = transProd k a j m` for `j < m`.
2. Construct recursively lifts `T m` of `t` near `C m` (`LiftStage`) and coefficient vectors
   `d m`, holomorphic near `C m`, with `T (m+1) - T m = ν m · d m` near `C m` and
   `‖transProd k a j m · d m‖ ≤ 2⁻ᵐ` on `C j` for all `j ≤ m` (`exists_next_stage`, with `ε`
   chosen from the finitely many bounds of the matrices `transProd k a j m` on the cubes
   `C j`, `j ≤ m`).
3. On the interior of `C j` put `B j = ∑_{m ≥ j} transProd k a j m · d m`, a uniformly convergent
   series of holomorphic maps (holomorphic by `differentiableOn_of_tendstoUniformlyOn`), and
   `S j = T j + ν j · B j`. The compatibility of the transition products gives
   `B j = d j + a j · B (j+1)`, hence `S (j+1) = S j` on the interior of `C j`. The sections
   `S j` therefore agree on overlaps, glue over `Y = ⋃ interior (C j)` (sheaf axiom `glue`), and
   the glued section lifts `t` because each `S j` does.
