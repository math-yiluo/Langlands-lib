# The Matsushima injection into complex Betti cohomology

For fixed-level automorphic forms of central character `χ`, tensor with the
vectors of the coefficient representation of character `χ⁻¹`.
The positive scalar acts trivially on this tensor product and its Lie
algebra generator acts by zero. Restriction from the full archimedean
pair to the norm-one pair is therefore a cohomology equivalence by
`actualUnitaryRelativeCohomologyEquiv`. Restriction commutes with the maps
on cochains induced by finite-adelic translation of the coefficients.

`cmHarrisRelativeBettiMap` composes this restriction, the map to cohomology
of global equivariant forms and inverse Betti–de Rham comparison. The
division hypothesis supplies the compact quotients for the injection to
forms and the Betti–de Rham equivalence. With positive real multipliers the
ball cover is the one used by these maps. The transporter naturality of
each comparison gives the transporter square for the composite.

`cmHarrisBettiNaturalRelativeComparison` sends the resulting Betti class
to the constant family on the index set, after extension of scalars. At
any chosen index, evaluation splits this diagonal. Pullback on the
product acts componentwise and commutes with the diagonal.
`exists_injective_cmHarrisAutomorphicBettiComparisonHom` uses the
fixed-vector comparison over the coefficient field, its preservation by
extension to `ℂ`, and `NaturalRelativeComparison.exists_heckeLinear_injective`
to obtain an injection of Hecke modules at every level.

The cochain construction follows the de Rham interpretation of relative
cohomology in Borel and Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups*, VII.5.1–5.2.
The component product uses the copies of the quotient appearing in the
complex uniformization of the Harris–Taylor tower.
