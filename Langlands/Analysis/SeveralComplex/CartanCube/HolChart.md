# Holomorphic charts on the complex points of a complex scheme

Module `Langlands.Analysis.SeveralComplex.CartanCube.HolChart`, namespace
`Langlands.Analysis.SeveralComplex.CartanCube`.

The link between holomorphic functions on open subsets of `ℂ^σ` (`stdHol`, module `StdHol`) and
the holomorphic functions on the complex points of a complex scheme `P : Over (Spec ℂ)` in the
sense of `complexHolomorphicSections` (module
`Langlands.Cohomology.ArtinComparison.ComplexHolomorphicSections`).

## Definitions

- `HolChart P σ`: an open set `Y ⊆ σ → ℂ`, an open set `range` of `complexPoints P`, and maps
  `toFun : (σ → ℂ) → complexPoints P`, `invFun : complexPoints P → (σ → ℂ)` that map `Y` and
  `range` into each other, are mutually inverse there, and are continuous on `Y` and on `range`;
  moreover a function analytic in the coordinates at `invFun y` composes with `invFun` to a
  function that is `IsComplexAnalyticAt` at `y ∈ range` (`isComplexAnalyticAt_comp`), and a
  function `IsComplexAnalyticAt` at `toFun x` composes with `toFun` to a function analytic at
  `x ∈ Y` (`analyticAt_comp`).
- `c.Φ V = range ∩ invFun⁻¹(V)` for an open `V ⊆ σ → ℂ`, and `c.Ψ W = Y ∩ toFun⁻¹(W)` for an open
  `W` of complex points.
- `c.ρ V : (stdHol (σ → ℂ)).sec V →ₐ[ℂ] complexHolomorphicSections P (c.Φ V)`, `f ↦ f ∘ invFun`.
- `c.pullFun hV g = g ∘ toFun` and `c.ρInv hV`, for `V ≤ Y`.

## Results

- Order properties: `mem_Φ`, `Φ_mono`, `Φ_le_range`, `toFun_mem_Φ`, `invFun_mem_of_mem_Φ`,
  `Φ_inf_le` (`c.Φ V ⊓ c.Φ W ≤ c.Φ (V ⊓ W)`), `mem_Ψ`, `Ψ_le_Y`, `Φ_Ψ_le` (`c.Φ (c.Ψ W) ≤ W`),
  `le_Φ_Ψ` (`W ≤ c.Φ (c.Ψ W)` for `W ≤ range`), `Φ_inf_Ψ_le`.
- `continuousAt_toFun`, `continuousAt_invFun` at points of `Y` and of `range`.
- `ρ_apply`, `ρ_resAlg` (`ρ` commutes with restriction).
- `pullFun_mem`: for `V ≤ Y` and a holomorphic function `g` on `c.Φ V`, `g ∘ toFun` is
  holomorphic on `V`.
- `ρ_ρInv`, `ρInv_ρ`, `ρ_bijective`: for `V ≤ Y`, `c.ρ V` is bijective with inverse `c.ρInv hV`.

## Proofs

`c.ρ V f` is holomorphic on `c.Φ V` by `isComplexAnalyticAt_comp` applied to the extension by
zero of `f`, which is analytic near each point of `V` because complex differentiable functions
on open subsets of `σ → ℂ` are analytic (module
`Langlands.Analysis.SeveralComplex.DifferentiableAnalytic`). Conversely, `pullFun_mem` uses
`analyticAt_comp`; analytic functions are complex differentiable. The inverse identities follow
from `left_inv` and `right_inv`.
