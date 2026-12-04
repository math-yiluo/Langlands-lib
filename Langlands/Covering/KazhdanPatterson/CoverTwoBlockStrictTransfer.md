# From eigenvalues on covered-Levi Jacquet modules to strict Jacquet exponents

Module `Langlands.Covering.KazhdanPatterson.CoverTwoBlockStrictTransfer`.

Let `σ` be a central two-cocycle on `GL_{s+1}(F)` with values in the `n`-th roots of unity, over a nonarchimedean local field with `(n : F) ≠ 0`. Let `D` be an open local splitting, which gives `σ.Extension` its topology, and let `ϖ ∈ Fˣ`. The isomorphism `kpWholeLeviEquiv σ D` identifies the covered Levi `kpStandardLevi σ univ` of all simple roots with `σ.Extension`.

## Declarations

- `kpJacquetWholeLeviIso σ D hn J X` is an isomorphism between two Jacquet modules of a smooth representation `X` of `σ.Extension`. The first is the normalized Jacquet module `Aubert.General.normalizedJacquetFunctor` of `X` along the standard parabolic of `J`, with radical `kpStandardUnipotent σ D hn J` and Levi `kpStandardLevi σ J`. The second is the covered-Levi Jacquet module `kpLeviJacquet σ D hn (Finset.subset_univ J)` of the pullback of `X` along `kpWholeLeviEquiv σ D`.
- `kpStrictJacquetExponents_of_levi_eigen`, **strict Jacquet exponents from covered-Levi eigenvalues**: suppose that for every simple root `b`, every eigenvalue of `kpFundamentalCentralLevi σ ϖ b` on the covered-Levi Jacquet module along `univ.erase b` of the pullback of `X` has norm less than one. Then `X` satisfies `KPStrictJacquetExponents σ D hn ϖ X`, the exponent hypothesis of `kpSquareIntegrable_of_strictJacquetExponents`.

## Proofs

`kpJacquetWholeLeviIso` is the published group transport `Aubert.General.GroupTransport.jacquetIsoApp` along `kpWholeLeviEquiv σ D`, composed with the pullback isomorphisms along the identification of `kpStandardLevi σ J` as a subgroup of the covered Levi of all simple roots. This is the construction of `kpNormalizedJacquetWholeLeviIso`, which it extends from genuine representations to all smooth representations.

For `kpStrictJacquetExponents_of_levi_eigen`, let `χ` be a central exponent of the normalized Jacquet module along `univ.erase a`. Its generalized central character space is nonzero. A nonzero vector `v` there is annihilated by `(z_a - χ(z_a)) ^ k` for the central element `z_a`. `CentralEigenspaceSplitting.exists_eigenvector_of_genEigenvector` gives an eigenvector `w` of `z_a` with eigenvalue `χ(z_a)`. The isomorphism `kpJacquetWholeLeviIso` intertwines the actions of the same Levi element, so it carries `w` to a nonzero eigenvector with the same eigenvalue on the covered-Levi Jacquet module. The hypothesis then gives `‖χ(z_a)‖ < 1`.

## Sources

This module identifies the two forms of the Jacquet modules and derives the exponent hypothesis of `kpSquareIntegrable_of_strictJacquetExponents` from the eigenvalue bounds of `CoverTwoBlockStrictConstituent`. Renard, *Représentations des groupes réductifs p-adiques* (French version of 9 July 2026), proof of Theorem VII.1.3, printed p. 225, applies Casselman's criterion (Theorem VII.1.2) to the constituent `π₁` of `i(ρ)` whose Jacquet modules carry only contracting exponents.
