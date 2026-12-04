# Proof of the restriction of the inversion target at the dual infinity

The module `Langlands.Correspondence.Laumon.InversionTargetInfinityRestrictionProof` proves
`Langlands.Henniart.Laumon.InversionTargetInfinityRestrictionStatement` of
`Langlands.Correspondence.Laumon.LocalFourierExchangedCompositionReduction` (theorem
`inversionTargetInfinityRestriction`). For a finite field `k`, a prime `ℓ ≠ char k` and lisse
sheaves `F` on `𝔾_m = gmOpen k`, the statement asks for a natural isomorphism

`a'^*(𝓗⁻¹(a^*(j_!F[1]) ⊗ ℚ̄_ℓ(-1))|η_∞')(1) ≅ F|η_∞'`,

where `j_!` is `zeroExtensionFunctor k ℓ (fourierLine k) (gmOpen k)`, `a(x) = -x` is
`fourierNegation k`, the restriction of `𝓗⁻¹` to the punctured trait `η_∞'` is
`lineEndCohomologyFunctor k ℓ .dualInfinity (-1)`, `a'^*(−)(1)` is
`localFourierReflectionTateFunctor ℓ .dualInfinity` and `F ↦ F|η_∞'` is
`gmEndRestriction k ℓ .dualInfinity`. This is the shifted restriction calculation for the
exchanged case of G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles
et conjecture de Weil*, Publ. Math. IHÉS 65 (1987), (2.5.6), p. 169. There Laumon applies the
inversion formula to the unshifted zero extension `j_!F`. The shift by `1` and the cohomology in
degree `-1` come from the perverse normalization of the Library's exchanged case (module
`Langlands.Correspondence.Laumon.LocalFourierExchangedCompositionReduction`). The cited
inversion formula, Théorème (1.2.2.1), p. 141, gives `a_*K(-1)` for the double transform of `K`
on the line, which is `a^*K(-1)` because the negation `a` is an involution.

## Proof

The statement is the case `e = .dualInfinity`, `n = 1` of
`inversionTargetEndRestrictionIso k ℓ e n` (module
`Langlands.Correspondence.Laumon.InversionTargetEndRestriction`), whose type for these values
is the displayed isomorphism; the theorem wraps it in `Nonempty`.
