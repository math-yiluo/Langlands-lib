# The Jacquet family on a section supported in the open cell

`BlockModels.JacquetFamily.eval_test` evaluates a Jacquet family on a test section. The data
are a block shape `B` of `GL_N`, blocks `π`, a unitary additive character `ψ`, a Haar measure
`μ` on `F`, a functional `ω` of the block tensor product and a family `Ω` with
`BlockModels.JacquetFamily F B π ψ μ ω Ω`.

Let `N₀` be a measurable subset of the domain of the Jacquet cell `jacquetCell F B μ`, of finite
cell measure. Assume that for every `n ∈ N₀` the element `long⁻¹ n` lies in the maximal compact
subgroup, and the Whittaker character `entrywiseCharacter ψ N` is trivial at `n`. Let `f₀` be a
section of the induced model at a parameter `s` whose value at `long⁻¹ n` is a fixed vector `w`
when `n ∈ N₀` and `0` for the other points `n` of the cell. Then

`Ω_s(f₀) = vol(N₀) · ω(w)`,

with the volume taken for the cell measure. The identity holds at every parameter `s`, not only
where the Jacquet integral converges.

## Proof

Take the direction `d i = -i`, whose real parts strictly decrease. `JacquetFamily.continues`
supplies, on the complex line through `s` in direction `d`, a presentation of the family on
which it agrees with Jacquet integrals of flat families of sections. The section `f₀` lifts to
such a flat family. The Library's `OpenCell.hasIntegral` (module `OpenCellComparisonProof`)
computes the Jacquet integral of a section of this shape as `vol(N₀) ω(w)`, independently of
the point of the line. The value of `Ω` at `s` is therefore the value at `0` of the constant
analytic function `vol(N₀) ω(w)`, by the `eval_zero` property of the presentation.
