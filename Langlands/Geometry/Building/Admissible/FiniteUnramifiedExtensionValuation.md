# Valuation rings of finite extensions of the maximal unramified field

Let `F` be a nonarchimedean local field, `K = inertiaFixedField F`, and `L` a finite
extension of `K`. Suppose the valuation `v` on `L` restricts on `K` to the `e`th power
of `MaximalUnramified.valuation F`. The theorem
`valuationSubring_henselian_and_residue_isAlgClosed_of_pow` gives Henselianity of
`v.valuationSubring` and algebraic closedness of its residue field. For a torus over
`L`, `isAlgebraicallyBounded_characterUnitLocus_of_pow` bounds the rational points
on which every rational character has `v`-value one, for the valuative relation on
`L` compatible with `v`. Both results allow inseparable extensions of `K`.

The proof uses the spectral valuation of the algebraic extension `L/F`. Evaluating
the restriction identity at zero gives `e ≠ 0`, so `v` extends the valuation of `F`
up to equivalence. Spectral integers are integral over the integers of `F`, hence
also integral over `v.valuationSubring`. This puts them in `v.valuationSubring`,
which is integrally closed in `L`. For the reverse inclusion, take a uniformizer
`π` of `F`. If `x` has `v`-value at most one and spectral value greater than one,
then `π⁻¹ x⁻ⁿ` has `v`-value greater than one for every natural `n`. For large enough
`n`, its spectral value is at most one, contradicting the first inclusion.

Completeness makes the base valued field Henselian. The Henselian extension
theorem for the spectral norm carries this property to `L`, and
`henselianIffValuationRingHenselian` transfers it to the valuation ring. The
spectral valuation on `L` restricts to that on `K`. The resulting extension of
valuation rings is integral by `spectral_integral`, and so is the induced
residue-field extension. The residue field on `K` is algebraically closed by
`MaximalUnramified.residueField_isAlgClosed`, making the residue-field map
bijective. Finally, equality of the two valuation rings identifies the
character unit loci and transports the spectral bounds of
`isAlgebraicallyBounded_spectralCharacterUnitLocus`.

These are field and valuation reductions for the strictly Henselian setting
of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §14.8, p. 505.
The comparison with the spectral valuation implements this reduction for the
integer normalization in `StabilizerTorusStatement`.
