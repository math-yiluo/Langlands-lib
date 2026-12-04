# Construction of the integral Fourier kernel on `A × D'`

`Langlands.Henniart.Laumon.infiniteKernelIntegralModel` proves
`InfiniteKernelIntegralModelStatement`. The model is the extension by zero of
the integer-valued Artin–Schreier character sheaf on the Fourier plane, in
degree zero, with lower bound `d = 0`.

1. `exists_integralAddChar` gives a finite coefficient field `E` and a lift
   `χ` of the given nontrivial `ℚ̄_ℓ` character into `𝒪_E`. The cardinality
   of `k` is a unit over `𝒪_E`. Its images under the constant section
   homomorphism and under the residue map are units in the condensed global
   sections and in `𝔽_E`. The residue character `reduceIntegralAddChar ℓ E χ`
   has `χ̄(c) − 1` a unit for some `c`.
2. `isLocallyFree_condensedArtinSchreierSheafOf` shows that the sheaf of the
   pairing `xx'` for `χ` is locally free, hence constructible. The target of
   `J := infiniteKernelPlaneOpen k : A × A' ↪ A × D'` is a relative affine line
   over the projective line `D'` over a field, so it is noetherian. Extension by
   zero along `J` therefore keeps the sheaf constructible. Because `J_!` is
   exact, its derived functor carries the single complex to the single complex
   of the extended sheaf. Bounded constructible complexes with `𝒪_E`
   coefficients on a noetherian scheme are derived complete by
   `derivedCompleteIntegers_of_boundedConstructible`. The single complex lies
   in degrees `≥ 0`. The private lemma
   `complete_nonnegative_openImmersionLowerShriek_single` proves both facts for
   any open immersion into a noetherian scheme and any locally free sheaf.
3. `derivedOpenImmersionShriekIso` commutes derived extension of scalars with
   extension by zero along `J`. Apply it to `𝒪_E → E` and to `E → ℚ̄_ℓ`, and
   use `nonempty_iso_ladicRationalization_artinSchreier` on the plane. The
   lifted character composed with `𝒪_E → E → ℚ̄_ℓ` is the given character. The
   resulting complex is the open extension of the rational Fourier kernel
   `arithmeticFourierKernel`. The chart comparison
   `infiniteKernelSourceRestrictionIso` identifies it with `c^* B̄_𝟙`, where
   `c` is the source affine chart.
4. Commute `𝒪_E → 𝔽_E` with the same extension by zero and apply
   `nonempty_iso_residue_artinSchreier`. The finite-coefficient comparison
   `nonempty_iso_finiteCoefficient_artinSchreierSheafOf` identifies the
   condensed residue sheaf on the plane with the pro-étale pullback of the
   étale character sheaf for `χ̄`. The finite-coefficient equivalence commutes
   with extension by zero by `finiteCoefficientDerivedOpenImmersionLowerShriekIso`.
   The pro-étale pullback commutes with it by
   `mapDerivedCategoryOpenImmersionLowerShriekComparisonUpperStarIso`. Both
   functors are exact, so they commute with single complexes. The result is the
   pro-étale pullback of the étale torsion kernel `infiniteFourierTorsionKernel`
   on `A × D'` in degree zero.

The integral model connects the torsion kernel of Katz–Laumon 1985 to the adic
kernel of Laumon 1987, Théorème (1.3.1.2), printed p. 146. In Katz–Laumon, the
character summand is split off in Lemme (2.4.2), p. 374 of Publ. Math. IHÉS 62.
Théorème (2.4.4), p. 376, states the universal local acyclicity of the projection
`A × D' → D'` relative to the character sheaf of `xx'` extended by zero, which
is the torsion kernel above. The derived completeness and the coefficient
comparisons express this construction in the pro-étale categories.
