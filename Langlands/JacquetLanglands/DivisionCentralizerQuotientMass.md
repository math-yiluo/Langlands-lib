# Equal centre-quotient masses for associated centralizer measures

The module `Langlands.JacquetLanglands.DivisionCentralizerQuotientMass` proves
`exists_equal_mass_centralizerQuotients`. Let `F` be a nonarchimedean local field of
characteristic zero, `D` a finite-dimensional central division algebra over `F` with its module
topology, which makes `D` a topological ring, `n > 0`, and `g ∈ GL_n(F)`, `x ∈ Dˣ` corresponding elements. Let `η` be a Haar
measure on `Fˣ`, carried to the scalar subgroups `Z_g` of `glCentralizer g` and `Z_x` of
`divisionCentralizer x` by `splitCentralizerScalars g hn` and `divisionCentralizerScalars x`
(module `Langlands.JacquetLanglands.DivisionCentralizerHaarTransport`). For associated
right-invariant Haar measures `μ` on `glCentralizer g` and `ν` on `divisionCentralizer x`, there
are quotient measures `a` on `Z_g \ glCentralizer g` and `b` on `Z_x \ divisionCentralizer x`,
compatible with `μ` and `ν` and the two images of `η`, with the same total mass, and that mass is
positive and finite. Here `GL_n(F)`, `Dˣ`, `Fˣ` and the quotients carry their Borel σ-algebras.

## Proof

`compatibleMeasureExists` (module `Langlands.Analysis.Local.QuotientMeasureExistence`) gives `a`
on the split side. Let `e = Corresponds.centralizerEquiv`. By
`Corresponds.centralizerEquiv_apply_splitCentralizerScalars`, `e` maps `Z_g` onto `Z_x`, matching
the two scalar identifications, so it induces a homeomorphism of the two quotients; let `b` be the
image of `a`. Compatibility is preserved by this transport (`isCompatible_map_equiv`, module
`Langlands.Analysis.Local.QuotientMeasureEquiv`). The image of `μ` under `e` is `ν`
(`Corresponds.map_centralizerEquiv_of_associated`) and the image of the scalar measure on `Z_g`
is the scalar measure on `Z_x`, so `b` is compatible with `ν`. The total masses agree because `b`
is an image of `a`. They are nonzero because compatible measures are nonzero, and finite because
the quotient on the division side is compact (`compactSpace_divisionSubgroup_centerQuotient`).
