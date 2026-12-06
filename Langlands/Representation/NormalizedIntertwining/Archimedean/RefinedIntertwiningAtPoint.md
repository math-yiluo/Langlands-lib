# Refining the blocks of an archimedean normalized operator at a point

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntertwiningAtPoint`,
for `GL_N(F)` with `F = ℝ` or `ℂ`, in the setting of
`Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`: blocks are representations
on spaces of smooth functions, `I(π, s)` is the `(𝔤, K)`-module `inducedKFinite π s` of the
block induction, and MW's normalized operators are given by `IsNormalizedHolomorphicAt` and
`IsNormalizedValue` for an archimedean parameter system `S` and the additive character `ψ_c`,
`c ∈ Fˣ`.

Let `B` be a block shape of `N` and `C i` a block shape of `B.size i` for every `i`
(`C : BlockRefinement B`). Suppose every block `π_i` is irreducible and admissible and is
presented as `π_i ≅ δ_{i,1}[v_{i,1}] × ⋯ × δ_{i,r_i}[v_{i,r_i}]` with irreducible admissible
blocks `δ_{i,j}` and real `v_{i,j}` (`IsProductPresentation (π i) (C i) (δ i) (v i)`: a bijective
map of `(𝔤, K)`-modules from `I(δ_i, v_i)` onto the `(𝔤, K)`-module of `π_i`).

With `e = B.flattenBlockEquiv C`, the family `D` on `B.flatten C` lists the `δ_{i,j}` in
consecutive order, `D_{e(i,j)} = δ_{i,j}`, and the refined parameter is
`t_{e(i,j)} = s_i + v_{i,j}`. The permutation `τ = refinedPermutation B C σ` sends the position
of `(i, j)` to the position of `(σ i, j)` in the refinement of the permuted shape: it moves the
list of block `i` whole to the place `σ i` and keeps its inner order.

`RefinedIntertwiningAtPointFor F S` says: for every `σ` and `s`, if `N(τ, D, ·)` is holomorphic at
`t`, then `N(σ, π, ·)` is holomorphic at `s`, and for every value `A` of `N(σ, π, ·)` at `s` and
every value `A'` of `N(τ, D, ·)` at `t` there are bijective maps of `(𝔤, K)`-modules
(`HarishChandraPair.coefficientIntertwiners`)

`T₁ : I(π, s) → I(D, t)` and `T₂ : I(σπ, σs) → I(τD, τt)` with `A' ∘ T₁ = T₂ ∘ A`.

`RefinedIntertwiningAtPointStatement` is the conjunction of the cases `ℝ` with
`realParameterSystem` and `ℂ` with `complexParameterSystem`. It is the archimedean counterpart
of `Langlands.NormalizedIntertwining.RefinedIntertwiningAtPointStatement`.

Mathematically, `T₁` and `T₂` are the identifications of induction in stages composed with the
inductions of the presentations of the `π_i`; the outer twist `|det|^{s_i}` adds `s_i` to every
inner exponent of block `i`. Since `τ` preserves the order within each list, its inversions are
exactly the pairs of inner blocks lying over inversions of `σ`. Under induction in stages these
pairs match the integration variables of the unipotent radical, so the unnormalized operators
correspond, and they index the factors of the normalizing factor: by MW §I.2 (5) (printed
p. 609) the normalizing factor of a product `L = δ_1[v_1] × ⋯` against another block is the
product of the factors of the `δ_j[v_j]`. Mœglin and Waldspurger use this comparison in §I.11
(printed p. 641) to pass from `N(w, π[b] ⊗ ⋯ ⊗ π[a])` to the operator on the discrete series
`δ_l[v_l + a + k − j]`.

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989),
  §I.11, printed pp. 641–642, and §I.2 (5), printed p. 609
  (`moeglin-waldspurger-1989-residual-spectrum`).
