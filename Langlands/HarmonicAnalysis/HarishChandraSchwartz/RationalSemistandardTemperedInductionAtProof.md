# Tempered induction at the prescribed semistandard compact: proof

`RationalSemistandard.temperedInductionAt` proves
`RationalSemistandard.TemperedInductionAtStatement`. Its conclusion keeps the
spherical function `rationalXi hK hPK` of the given compact `K` and minimal
parabolic, and the height `rationalHeight ρ` of the given closed matrix
representation.

**Standard presentation.** `exists_standard_presentation` gives a generic
cocharacter `ξ` and a set `J` of simple roots for `ξ` such that the
semistandard index `p` equals `SemistandardSpectralIndex.ofStandard` at
`ξ` and `J`. Its parabolic, Levi and unipotent radical are therefore the
standard ones for `ξ`. `J` is rewritten as the root set of the finite set
`I` of simple roots it contains, and `p` is substituted. The central
subgroup `C`, the Haar measure `μC` and the square-integrability
hypothesis are carried along unchanged.

**The compact in the new chamber.** `IsIwasawaPair.rationalChangeMinimal`
moves the Iwasawa decomposition `G(F) = P₀(F) K` to the minimal parabolic
of `ξ`. The private lemma `hasParabolicFactorization_changeChamber` proves
`HasParabolicFactorization i ξ K` from the Weyl representatives and the
parabolic factorization for `ν` contained in `SpecialCompactProperties`.
It applies `mul_mem_iff_of_weylRepresentatives` to the cocharacter that
`standardCocharacter` attaches to each standard parabolic of `ξ`, with
the semidirect decomposition `isSemidirectDecomposition_standard`.
`standardLeviIwasawaFactorsAt_of_factorization` then gives the Iwasawa
pair `hMK` in the literal Levi `M_J(F)` for the traces of the minimal
parabolic and of `K`.

**The bound on the Levi (Waldspurger III.1.2).** `hasSpecialPacketCompact`
supplies an auxiliary compact `K0` with a simultaneous standard basis and,
for every standard Levi, a Cartan covering. On the Levi scheme of `J`, the
trace of `K0` is compact by `isCompact_leviSchemeCompact` and inherits both
by `SimultaneousStandardBasisAt.leviScheme` and
`finiteCartanCovering_leviScheme`. With these inputs,
`hasXiBoundedCoefficients_standardLeviCentralSubgroupSquareIntegrable`
bounds every smooth coefficient of the inducing representation by a
constant times `rationalLeviXi hK hMK`, the spherical function of the trace
of the original `K`. `K0` enters only as a structural input of this
theorem and does not appear in the bound. With exponent zero this is the
tempered-growth condition on the Levi for the restriction of the height
of `ρK` below.

**Adapted matrix height.** `rationalCompactHeightAdaptation` gives a
matrix `g` such that `ρK = ρ.conjugate g` is a closed matrix representation
with `K ≤ rationalHeightSubgroup ρK`, so that `ρK` maps `K` into
`GL_N(𝒪)`.

**Induction (Waldspurger III.2.3).** `rationalHasTemperedCoefficients_normalizedInduction`,
applied in the chamber `ξ` with the height of `ρK`, gives tempered
coefficients for the normalized induced representation with respect to
the spherical function of `K` for the minimal parabolic of `ξ`.
`rationalXi_changeMinimal` identifies this spherical function with
`rationalXi hK hPK`. `isRationalTempered_iff` compares the heights of the
closed representations `ρK` and `ρ`, which gives the bound for `ρ`.
