# Degree-zero direct-image comparison for relative projective space

For a scheme `Y` over `Spec ℂ` and `n : ℕ`, `complexProjectiveSpace n Y` is the relative
projective space `projectiveSpaceOver n Y.left`, viewed over `Spec ℂ` through its
structure morphism to `Y.left` followed by `Y.hom`. `complexProjectiveSpaceProjection n Y`
is that structure morphism, as a morphism over `Spec ℂ`.

Assume that `Y` is reduced and locally of finite type over `ℂ`. For a coherent algebraic
module `F` on `ℙⁿ_Y`, `ProjectiveSpaceModuleDirectImageComparisonStatement` asserts that the
component at `F` of the direct-image comparison along the projection is an isomorphism.
Its source is the analytification of `π_* F`. Its target is the direct image of the
analytification of `F` along the map of complex points `ℙⁿ_Y(ℂ) ⟶ Y(ℂ)`. This file states
the assertion and does not prove it.

The source is SGA 1, Exposé XII, Théorème 4.2, case 1, in degree zero (printed p. 248,
PDF p. 264). Its proof of the projective case first reduces to `X = ℙʳ_Y`. Over `Y = Yᵃⁿ`
it shows that `fᵃⁿ_* O_P = O_Y` and that `Rᵖ fᵃⁿ_* O_P = 0` for `p > 0`. These are
computed with Laurent series over the standard cover of `ℙʳ_Y` by `r + 1` opens isomorphic
to `B × Eʳ`, where `B` is a ball in an affine space. The argument then copies the lemma of
Serre's *Géométrie algébrique et géométrie analytique* that SGA 1 cites there as n° 12,
lemme 5, with cohomology groups replaced by cohomology sheaves.

The reduced hypothesis on `Y` matches the scalar sheaves of holomorphic functions on complex
points used by `ComplexModuleMorphisms`. Since `Y` is reduced, these are the analytic
structure sheaves of `Y` and of `ℙⁿ_Y`.

Together with `ClosedImmersionModuleDirectImageComparisonStatement`, this statement implies
`ProjectiveModuleDirectImageComparisonStatement`. That deduction is
`projectiveModuleDirectImageComparison_of_closedImmersion_of_projectiveSpace`.

A. Grothendieck et al., *Revêtements étales et groupe fondamental*, SGA 1, Exposé XII,
§4. Literature ID `sga1-arxiv-math-0206203v2`.
