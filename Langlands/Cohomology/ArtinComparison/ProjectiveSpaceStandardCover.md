# The standard affine cover of relative projective space and its complex points

For a scheme `S`, relative projective space `projectiveSpaceOver n S` is the base change of the
integral model `ℙⁿ_ℤ = Proj ℤ[x₀, …, xₙ]` along `S ⟶ Spec ℤ`. The map
`projectiveSpaceOver.toIntegralAtUniverse n S : ℙⁿ_S ⟶ ℙⁿ_ℤ` is the second projection.

- `projectiveSpaceStandardOpen n S i` is the standard open `D₊(xᵢ)` of `ℙⁿ_S`, defined as the
  preimage under `ℙⁿ_S ⟶ ℙⁿ_ℤ` of the basic open `Proj.basicOpen` of `xᵢ`, for the grading of
  `ℤ[x₀, …, xₙ]` by total degree (`Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading`).
- `iSup_projectiveSpaceStandardOpen`: the opens `D₊(x₀), …, D₊(xₙ)` cover `ℙⁿ_S`. This is the
  preimage of the covering `Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top` of
  `ℙⁿ_ℤ`.
- `isAffineHom_toIntegralAtUniverse`: when `S` is affine, `ℙⁿ_S ⟶ ℙⁿ_ℤ` is an affine morphism,
  as the base change of the affine morphism `S ⟶ Spec ℤ`.
  `isAffineOpen_projectiveSpaceStandardOpen` deduces that each `D₊(xᵢ)` is affine, being the
  preimage of the affine open `D₊(xᵢ)` of `ℙⁿ_ℤ` (`Proj.isAffineOpen_basicOpen`, `xᵢ` having
  degree `1`).
- `isSeparated_projectiveSpaceOver`: over an affine base, `ℙⁿ_S` is separated, because
  `ℙⁿ_S ⟶ S` is proper (`isProper_projectiveSpaceOver`) and `S` is affine.
  `isAffineOpen_iInf_projectiveSpaceStandardOpen` concludes that every nonempty finite
  intersection `D₊(x_{i₁}) ∩ ⋯ ∩ D₊(x_{iₖ})` is affine (`IsAffineOpen.iInf`).
- For a complex scheme `X` (an object of `Over (Spec ℂ)`), `complexZariskiOpen_iInf` states that
  the complex points of a finite intersection of Zariski opens are the intersection of their
  complex points.
- `complexProjectiveSpaceStandardOpen n Y i` is the open `D₊(xᵢ)(ℂ)` of the complex points of
  `complexProjectiveSpace n Y`, and `iSup_complexProjectiveSpaceStandardOpen` proves that these
  opens cover `ℙⁿ_Y(ℂ)`.

These are the opens used by Grothendieck in SGA 1, Exposé XII, proof of Théorème 4.2, case 1)
(printed p. 248), as the standard cover of `ℙʳ` over a ball, and by Serre in *Géométrie
algébrique et géométrie analytique*, n° 16, as the cover by the opens `Uᵢ = {tᵢ ≠ 0}`.
