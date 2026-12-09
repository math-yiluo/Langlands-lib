# Local Čech exactness of the analytic twisting sheaves on relative projective space

## Statement

Let `Y` be a complex scheme (an object of `Over (Spec ℂ)`) that is affine, reduced and locally of
finite type. Let `π : ℙⁿ_Y ⟶ Y` be `complexProjectiveSpaceProjection n Y` and let `d ≥ 0` be an
integer. Write `𝒪(d)ᵃⁿ` for the analytification
`(complexModuleAnalytification (complexProjectiveSpace n Y)).obj` of the `d`-th tensor power
`tensorPowModule (projectiveSpaceOver n Y.left) (projectiveSpaceTwistingSheaf n Y.left) d` of
the hyperplane sheaf.

`ProjectiveSpaceTwistCechExactStatement` asserts, for every `q : ℕ`,

`IsLocallyCechExact (𝒪(d)ᵃⁿ).val.presheaf (complexPointMap π) (complexProjectiveSpaceStandardOpen n Y) q`.

This is about the alternating Čech complexes of `𝒪(d)ᵃⁿ` for the cover of `ℙⁿ_Y(ℂ)` by the
complex points `D₊(x₀)(ℂ), …, D₊(xₙ)(ℂ)` of the standard opens. These complexes are exact in
degree `q + 1` locally over `Yᵃⁿ`. Take an open `V ⊆ Yᵃⁿ`, a point `b ∈ V` and a Čech cocycle
of degree `q + 1` of `𝒪(d)ᵃⁿ` over `(πᵃⁿ)⁻¹(V)`. Then there is an open `V' ⊆ V` containing `b`
over whose preimage the cocycle is a coboundary. `IsLocallyCechExact` and the Čech cochains
are defined in `Langlands.Cohomology.ArtinComparison.LocalCechExactness`; the standard opens are
in `Langlands.Cohomology.ArtinComparison.ProjectiveSpaceStandardCover`.

This file states the assertion and does not prove it.

## Mathematical origin

The statement is the computation in case 1) of the proof of Grothendieck, SGA 1, Exposé XII,
Théorème 4.2 (source `sga1-arxiv-math-0206203v2`, printed p. 248, PDF p. 264). There Grothendieck
reduces to a base `Y` that is a ball `B` of an affine space and considers the standard cover of
`ℙʳ_B` by `r + 1` opens isomorphic to `B × Eʳ`. These opens are Stein, so Čech cohomology of the
cover computes `Hᵖ(ℙʳ_B, 𝒪)`. Writing sections on the opens and their intersections as Laurent
series, an easy computation gives `Hᵖ(ℙʳ_B, 𝒪) = 0` for `p > 0`. Serre indicates the same
Laurent series computation for `ℙʳ(ℂ)` in *Géométrie algébrique et géométrie analytique*
(source `serre-1956-gaga`), footnote (4) to n° 13 (printed p. 21), using the cover of n° 16.

The statement applies this as follows.

1. Embed `Yᵃⁿ` as a closed analytic subset of some `ℂᴺ` and let `V'` be its intersection with a
   small ball around `b`. Then `(πᵃⁿ)⁻¹(V')` is `V' × ℙⁿ(ℂ)`. The finite intersections of the
   standard opens in it are of the form `V' × (ℂˣ)ᵃ × ℂⁿ⁻ᵃ`, which are Stein.
2. The cochains of `𝒪(d)ᵃⁿ` over these intersections expand as Laurent series in the
   homogeneous coordinates. The monomials of total degree `d` replace those of degree `0`, and
   the coefficients are holomorphic on `V'`.
3. The combinatorial computation of the cohomology of `𝒪(d)` on projective space then shows
   that the complex is exact in positive degrees for `d ≥ 0`.

The restriction `d ≥ 0` keeps every positive degree exact: for `d ≤ -n - 1` the top degree `n`
is not.
