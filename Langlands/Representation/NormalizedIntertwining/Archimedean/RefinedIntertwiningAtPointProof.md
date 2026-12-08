# Refining the blocks of an archimedean normalized operator at a point: the proof

Module
`Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntertwiningAtPointProof`,
namespace `Langlands.NormalizedIntertwining.Archimedean`.

## Statement

`refinedIntertwiningAtPoint : RefinedIntertwiningAtPointStatement` proves the statement of the
module `Archimedean.RefinedIntertwiningAtPoint`, over `ℝ` with `realParameterSystem` and over
`ℂ` with `complexParameterSystem`. Let `B` be a block shape of `N` and `C i` a block shape of
`B.size i`. Suppose every block `π_i` is irreducible and admissible, every refined block
`δ_{i,j}` is irreducible and admissible, and every `π_i` is presented as
`δ_{i,1}[v_{i,1}] × ⋯ × δ_{i,r_i}[v_{i,r_i}]` with real exponents `v_{i,j}`
(`IsProductPresentation`). Let `D` be the refined family, `t s` the refined point
(`s_i + v_{i,j}` at `(i, j)`) and `τ = refinedPermutation B C σ`. If the normalized operator
`N(τ, D, ·)` of the refined family is holomorphic at `t s`, then `N(σ, π, ·)` is holomorphic at
`s`, and for every value `A` of `N(σ, π, ·)` at `s` and every value `A'` of `N(τ, D, ·)` at `t s`
there are bijective maps of `(𝔤, K)`-modules `T₁`, `T₂` with `A' ∘ T₁ = T₂ ∘ A`
(Mœglin–Waldspurger 1989, §I.11, printed p. 641, and §I.2 (5), printed p. 609).

## Proof

The theorem is one application of the reduction

`refinedIntertwiningAtPoint_of : ProductParameterStatement → RefinedPullbackStatement →
RefinedIntertwiningAtPointStatement`

of the module `Archimedean.RefinedIntertwiningAtPointReduction` to the theorems proving its two
premises:

- `productParameter : ProductParameterStatement` (module `Archimedean.ProductParameterProof`):
  an irreducible product `δ_1[v_1] × ⋯ × δ_r[v_r]` has a Langlands parameter, and every Langlands
  parameter of it is a reordering of the concatenation of the parameters of the `δ_j` twisted
  by the `v_j`. The reduction uses this identification of parameter lists up to permutation to
  match the `L`-parts of the normalizing factors of `σ, π` and `τ, D` (MW §I.2 (5)).
- `refinedPullbackStatement_proof : RefinedPullbackStatement` (module
  `Archimedean.RefinedPullbackProof`): there are bijective maps `T₁ s`, `T₂ s` of
  `(𝔤, K)`-modules realizing induction in stages, such that every meromorphic family `P'` for
  `τ, D` whose denominator is nonzero somewhere on the image of `t` pulls back along `t` to a
  meromorphic family `P` for `σ, π`, with denominator `P'.den ∘ t` and numerator conjugate to
  that of `P'` by `T₁`, `T₂`; if `P'` presents the unnormalized intertwining integral for an
  additive Haar measure, so does `P` for the same measure (MW §I.11).

The reduction then proceeds as follows. From a normalized presentation `P'` of `N(τ, D, ·)`
regular at `t s₀`, the pullback `P` satisfies the defining identity of a normalized presentation
of `N(σ, π, ·)` with the `L`-parts of `σ, π` but the `ε`-part `E_τ ∘ t` of `τ, D`, since the
`ε`-parts are not compared. Rescaling the numerator of `P` by the `ε`-part `E_σ` of `σ, π` and
its denominator by `E_τ ∘ t`, both entire and without zeros, gives a normalized presentation of
`N(σ, π, ·)` regular at `s₀`; this proves holomorphy at `s₀`. For values `A` and `A'`, the value
at `s₀` of the rescaled pullback of the presentation of `A'` is `A`, because two normalized
presentations of `N(σ, π, ·)` agree after clearing denominators
(`normalizedPresentation_cross_eq`): their unnormalized presentations both give the convergent
intertwining integral on a nonempty open inversion cone, so they satisfy the cross identity by
the identity theorem `MeromorphicFamily.cross_eq_of_eqOn_open` (module
`Archimedean.CrossIdentity`), and their normalizing factors agree because, by
`productParameter` applied to the presentation of `π_i`, any two Langlands parameters of `π_i`
are reorderings of the same twisted concatenation.
Hence `A' ∘ T₁ s₀ = κ⁻¹ • T₂ s₀ ∘ A` with the nonzero
quotient `κ = E_σ(s₀) / E_τ(t s₀)`, and `T₁ s₀` and `κ⁻¹ • T₂ s₀` are the required bijective
maps.

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989),
  §I.11, printed pp. 641–642, and §I.2 (5), printed p. 609
  (`moeglin-waldspurger-1989-residual-spectrum`).
