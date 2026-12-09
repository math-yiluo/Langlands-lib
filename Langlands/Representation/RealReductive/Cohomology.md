# `(𝔤, K)`-cohomology with coefficients, Euler–Poincaré numbers and their twisted versions

Module `Langlands.Representation.RealReductive.Cohomology`, namespace
`Langlands.RealReductive.RealReductiveGroup`. For a linear real reductive group
`R : RealReductiveGroup 𝔸 G` with maximal compact subgroup `K = R.maximalCompact`,
complexified Lie algebra `𝔤_ℂ = R.complexLieAlgebra` and pair data
`R.harishChandraPair : HarishChandraPair R.maximalCompact R.complexLieAlgebra` (module
`Langlands.Representation.RealReductive.Pair`), the module defines the relative Lie algebra
cohomology `H^q(𝔤, K; V ⊗ W)`, its Euler–Poincaré number, and the twisted Euler–Poincaré
number of an automorphism. It imports only `Langlands.Representation.RealReductive.Pair` and
Mathlib's `LinearAlgebra.Trace`, and contains definitions only.

Throughout, `(ρ, π)` is a pair on a complex vector space `V`, with
`ρ : Representation ℂ R.maximalCompact V` and `π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V`
(in the statements, the Harish-Chandra module of an admissible representation of `G`), and
`(σK, σ)` is a second such pair on `W` (in the statements, a finite-dimensional
representation of `G` restricted to `K` and differentiated). The definitions take any such
data; the hypotheses that make them the cohomology of `(𝔤, K)`-modules are made in the
statements that use them.

## Definitions

- `R.cohomologyWithCoefficients ρ π σK σ q`, an `abbrev` for
  `R.harishChandraPair.tensorCohomology ρ π σK σ q` (module
  `Langlands.Representation.Archimedean.HarishChandraPair`). This is
  `H^q(𝔤, K; V ⊗ W)`: `K` acts on `V ⊗ W` by `ρ(k) ⊗ σK(k)` and `X ∈ 𝔤_ℂ` by
  `π(X) ⊗ 1 + 1 ⊗ σ(X)`; the cochains of degree `q` are the alternating `q`-linear maps
  `𝔤_ℂ^q → V ⊗ W` that vanish when one argument lies in `𝔨_ℂ`, are `𝔨_ℂ`-equivariant and
  are `K`-equivariant (`HarishChandraPair.cochains`), that is `Hom_K(Λ^q(𝔤/𝔨), V ⊗ W)`; the
  cohomology is cocycles (`HarishChandraPair.cocycles`, the kernel of the
  Chevalley–Eilenberg differential) modulo coboundaries (`HarishChandraPair.coboundaries`).
- `R.eulerPoincare ρ π σK σ : ℂ`, the Euler–Poincaré number
  `ep(𝔤, K; V ⊗ W) = ∑_q (-1)^q dim_ℂ H^q(𝔤, K; V ⊗ W)`, the sum running over
  `q = 0, …, dim_ℂ 𝔤_ℂ`. Cochains of degree `q > dim_ℂ 𝔤_ℂ` are zero, so no cohomology is
  left out. The dimension is `Module.finrank`, which is `0` for an infinite-dimensional
  space; the statements use the number where the cohomology is finite-dimensional
  (Harish-Chandra modules of finite length tensored with finite-dimensional ones,
  Borel–Wallach 2000, I.5).
- `R.IsTwistedCohomologyOperator ρ π σK σ L A q T`, for a `ℂ`-linear map
  `L : 𝔤_ℂ → 𝔤_ℂ`, applied to the Lie algebra arguments of cochains, a `ℂ`-linear map
  `A : V ⊗ W → V ⊗ W` and a `ℂ`-linear map
  `T : H^q(𝔤, K; V ⊗ W) → H^q(𝔤, K; V ⊗ W)`: for every pair of cocycles `c`, `c'` of degree
  `q` with `c' = A ∘ c ∘ Λ^q L`, that is `c'(X_1, …, X_q) = A(c(L X_1, …, L X_q))`, the map
  `T` sends the class of `c` to the class of `c'`. The condition is a relation between
  classes of pairs of cocycles; it says nothing about cocycles `c` whose image
  `A ∘ c ∘ Λ^q L` is not a cocycle.
  The intended data come from an automorphism `α` of `G` preserving `K`, acting on the
  coefficients by a linear map `A` with `A ∘ r(k) = r(α(k)) ∘ A` for the action `r` of `K`
  on `V ⊗ W` and `A ∘ r(X) = r(dα X) ∘ A` for the action of `𝔤_ℂ` (this is the case when
  `V ⊗ W` is a representation of `G ⋊ ⟨α⟩` and `A` the action of `α`). Transport of
  structure acts covariantly on the values and contravariantly on the arguments of a
  cochain, so it takes `L = d(α⁻¹)`, the differential of the inverse: if `c` is
  `K`-equivariant, then
  `c'(Ad(k) X) = A c(Ad(α⁻¹(k)) L X) = A r(α⁻¹(k)) c(L X) = r(k) c'(X)`, and `L` preserves
  `𝔨_ℂ` and the bracket, so `c ↦ A ∘ c ∘ Λ^q L` commutes with the Chevalley–Eilenberg
  differential and sends cocycles to cocycles and coboundaries to coboundaries. Under these
  hypotheses a `T` with the property exists and is unique: it is the map induced on
  cohomology. With the forward differential `dα` in place of `d(α⁻¹)` the cochain map need
  not preserve cocycles when `α² ≠ 1` (for instance for a cyclic permutation of the
  factors of `(ℝ_{>0})³` acting on `ℂ³` by the diagonal representation). In the statements
  `α = θ` is an involution, so `d(θ⁻¹) = dθ` and `L = dθ`, with `A = I ⊗ θ_W` for
  intertwining operators `I` on `V` and `θ_W` on `W`.
- `R.HasTwistedEulerPoincare ρ π σK σ L A e`, for `e : ℂ`: there are linear maps
  `T_q` of `H^q(𝔤, K; V ⊗ W)`, one for each `q`, with
  `R.IsTwistedCohomologyOperator ρ π σK σ L A q T_q`, and
  `e = ∑_q (-1)^q tr(T_q)` over `q = 0, …, dim_ℂ 𝔤_ℂ`. The trace is `LinearMap.trace`,
  which is `0` on a space that is not finite free; where the cohomology is finite-dimensional
  and the cochain map preserves cocycles and coboundaries, `T_q` is unique and `e` is the
  twisted Euler–Poincaré number `ep(α; 𝔤, K; V ⊗ W)`.

## Sources

- Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
  Reductive Groups*, 2nd ed. (2000), I.5, printed pp. 16–18 (relative Lie algebra
  cohomology `H^*(𝔤, K; V)` of a pair, by the complex `Hom_K(Λ^*(𝔤/𝔨), V)`; the case of a
  disconnected `K` is I.5.1, p. 16). `R.cohomologyWithCoefficients` is this cohomology with
  `V ⊗ W` as coefficients, and `R.eulerPoincare` is the alternating sum of its dimensions.
- Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991), §7,
  Proposition 12, printed p. 615: for an automorphism `α` of finite order of `G` preserving
  `K`, with `G⁺ = G ⋊ ⟨α⟩`, a finite-dimensional representation `F` of `G⁺` and an admissible
  representation `π` of finite length of `G⁺`, the number
  `∑_i (-1)^i tr(α* | H^i(𝔤, K; π ⊗ F̌))`, where `α*` is "l'opérateur induit par `α` en
  `𝔤`-`K`-cohomologie" (p. 615). The source gives no formula for `α*`; the action that `α`
  induces by transport of structure on the cochains `Hom_K(Λ^q(𝔤/𝔨), π ⊗ F̌)` is
  `c ↦ (π(α) ⊗ F̌(α)) ∘ c ∘ Λ^q Ad(α)⁻¹`, so `R.HasTwistedEulerPoincare` with
  `A = π(α) ⊗ F̌(α)` and `L = d(α⁻¹) = Ad(α)⁻¹` on `𝔤_ℂ` expresses that this number is
  `e`.
- Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales
  de GL(n)*, Publ. Math. IHÉS 73 (1991), §3.2, printed pp. 110–111: for an involution `θ`,
  intertwining operators `I_θ` of `π` and `θ_ξ` of `ξ` with `I_θ² = 1` and `θ_ξ² = 1`, `θ` acts
  on a cochain `λ` by `(θλ)(X) = (I_θ ⊗ θ_ξ)(λ(θX))`. This is the cochain map
  `λ ↦ A ∘ λ ∘ Λ^q L` with `A = I_θ ⊗ θ_ξ` and `L = dθ`; for an involution
  `dθ = d(θ⁻¹)`, so the actions of Labesse and Clozel agree.

## Conventions

- The coefficients are written `V ⊗ W` in the order of the Library's `tensorCohomology`.
  Labesse's `π ⊗ F̌` is the case `W = F̌`; the design note
  `notes/representation/real-reductive-groups-design.md` (WP10, WP11) writes the
  coefficients as `π ⊗ F` with `F` playing the role of Labesse's `F̌`.
- All numbers are complex: `eulerPoincare` casts the dimensions to `ℂ`, and the traces of the
  twisted version are complex.
