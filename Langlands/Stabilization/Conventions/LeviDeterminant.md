# The spaces `a_M^{G⁰}` and `a_M^G` of a Levi subgroup of a twisted group

Module `Langlands.Stabilization.Conventions.LeviDeterminant`. It defines the linear algebra
in which Arthur's and Kottwitz–Shelstad's choices of the space carrying `det(w − 1)` are
compared; the comparison itself is stated in
`Langlands.Stabilization.Conventions.LeviDeterminantStatement`.

Sources: Arthur, *The endoscopic classification of representations*, 2013
(`arthur-2013-endoscopic-classification`), §3.1, p. 126, and §3.2, p. 136.

## Origin

Let `G = (G⁰, θ, ω)` be one of Arthur's triplets (§3.1, (3.1.3)) and `M` a Levi subgroup of
`G⁰` containing the fixed minimal Levi subgroup `M₀`. Arthur (p. 126) composes the projection
`a_M → a_{G⁰}` with the quotient map `a_{G⁰} → a_{G⁰,θ} = a_{G⁰} / {X − Ad(θ) X}` onto the
`θ`-coinvariants, which he identifies with `a_G = a_{G⁰}^θ`. He writes `a_M^G` for the null
space of this composite in `a_M`, and the coefficient of `w ∈ W(M) = Norm(A_M, G)/M` in the
twisted discrete part (3.1.1) is `|det(w − 1)_{a_M^G}|⁻¹`. On p. 136 he remarks that with the
Haar measures of Kottwitz–Shelstad this determinant would have to be taken on `a_M^{G⁰}`, the
null space of `a_M → a_{G⁰}` alone, and that the difference is the factor
`|π₀(κ_G)|⁻¹ = |det(Ad(θ) − 1)_{a_{G⁰}^G}|⁻¹` of (3.2.5).

The module keeps only the data this comparison needs: the real vector space `a_M` with two
complementary subspaces `a_M^{G⁰}` and `a_{G⁰}`, and a linear automorphism of `a_{G⁰}`
standing for `Ad(θ)`. It does not construct these from a group.

## Definitions

- `TwistedLeviSpaces V`: a real vector space `V` (standing for `a_M`) with subspaces
  `center` (`a_{G⁰}`) and `relative` (`a_M^{G⁰}`), a proof `isCompl` that `relative` and
  `center` are complementary, and a linear automorphism `theta` of `center` (`Ad(θ)`).
- `toCenter`: the projection `a_M → a_{G⁰}` along `a_M^{G⁰}` (Mathlib's
  `Submodule.projectionOnto`).
- `thetaRelative`: the image of `Ad(θ) − 1` in `a_{G⁰}`, viewed in `a_M`. It is the kernel of
  the quotient map `a_{G⁰} → a_{G⁰,θ}`, written `a_{G⁰}^G` in (3.2.5).
- `arthurRelative`: Arthur's `a_M^G`, the preimage under `toCenter` of the image of
  `Ad(θ) − 1`, that is, the null space of `a_M → a_{G⁰} → a_{G⁰,θ}`.
- `IsWeylAction w`: the property of a linear map `w` of `a_M` that it preserves `a_M^{G⁰}` and
  acts on `a_{G⁰}` by `Ad(θ)`. The action on `a_M` of an element of `Norm(A_M, G)` has this
  property: such an element `x ⋊ θ` (`x ∈ G⁰`) normalizes `G⁰` and `M`, hence preserves
  `a_M^{G⁰}`, and the inner part `x` acts trivially on `a_{G⁰}`. The predicate only records
  these two properties.
