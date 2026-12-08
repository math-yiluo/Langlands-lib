# The direct-image comparison on the nonnegative twists of relative projective space

Let `Y` be a complex scheme (an object of `Over (Spec ℂ)`) that is affine, reduced and
locally of finite type over `ℂ`, and let `π : ℙⁿ_Y ⟶ Y` be the projection
`complexProjectiveSpaceProjection n Y` from relative projective space
`complexProjectiveSpace n Y`. For `d : ℕ` write `𝒪(d)` for
`tensorPowModule (projectiveSpaceOver n Y.left) (projectiveSpaceTwistingSheaf n Y.left) d`,
the `d`-th tensor power of the twisting sheaf `𝒪(1)` of `ℙⁿ_Y`.

`ProjectiveSpaceTwistComparisonStatement` asserts that for every such `Y`, every `n : ℕ` and
every `d : ℕ`, the component at `𝒪(d)` of the direct-image comparison
`complexModuleDirectImageComparison (complexProjectiveSpaceProjection n Y)`,

`(π_* 𝒪(d))ᵃⁿ ⟶ πᵃⁿ_* (𝒪(d)ᵃⁿ)`,

is an isomorphism of sheaves of holomorphic modules on `Y(ℂ)`. Here `ᵃⁿ` is analytification of
modules (`complexModuleAnalytification`) and `πᵃⁿ_*` is the direct image along
`ℙⁿ_Y(ℂ) ⟶ Y(ℂ)` (`complexModulePushforward`). This file states the assertion and does not
prove it.

## Mathematical origin

With homogeneous coordinates `x₀, …, xₙ`, the module `π_* 𝒪(d)` on the affine scheme `Y` is
free on the monomials of degree `d`, so its analytification is the free module of
homogeneous polynomials of degree `d` with holomorphic coefficients. The assertion is that
over every open `V ⊆ Y(ℂ)` the holomorphic sections of `𝒪(d)ᵃⁿ` on `ℙⁿ × V` are exactly these
polynomials.

For `Y` a point this is the degree-zero part of Serre's Lemme 5 in GAGA, n° 13: the comparison
`Hᵠ(X, 𝒪(d)) ⟶ Hᵠ(Xʰ, 𝒪(d)ʰ)` is bijective for projective space `X`. The relative statement is
the case `q = 0`, `f = π`, `F = 𝒪(d)` of SGA 1, Exposé XII, Théorème 4.2, which asserts that
`(Rᵠf_* F)ᵃⁿ ⟶ Rᵠfᵃⁿ_* (Fᵃⁿ)` is an isomorphism for a proper morphism `f` of complex schemes
locally of finite type and a coherent module `F`.

This is the base case of the reduction of degree-zero relative GAGA for `π`
(`ProjectiveSpaceModuleDirectImageComparisonStatement`) to modules built from twists of
`𝒪`.

## Sources

- J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956),
  n° 13, Lemme 5 (printed p. 21, PDF p. 22), literature ID `serre-1956-gaga`.
- A. Grothendieck et al., *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII,
  §4, Théorème 4.2 (printed p. 248, PDF p. 264), literature ID `sga1-arxiv-math-0206203v2`.
