# Split orbital integrals of cusp forms

`RealReductiveGroup.HasVanishingSplitOrbitalIntegrals` is the regular orbital
vanishing condition used in the first assertion of Wallach, *Real Reductive
Groups I*, §7.5.4, expressed on the zero group. It tests all θ-stable Cartans
of positive split rank and all compatible quotient measures formed with Haar
measures on the zero group and the Cartan subgroup, the latter also right
invariant. This internal formulation uses the unnormalized orbital integral.
It only asserts an equality to zero. Absolute convergence is separate, as the
Bochner integral is defined to be zero for a nonintegrable function.

`IsFullGroupCuspForm.hasVanishingSplitOrbitalIntegrals` proves this condition
for the restriction of a full group cusp form when the group has inner type.
`IsFullGroupCuspForm.split_orbital_eq_zero` gives the individual equalities.
The argument implements the constant term mechanism of Wallach §7.4.10(2).

Choose a cuspidal parabolic attached to the split part of the Cartan. If its
nilradical were zero, every positive root space would vanish. The common
root kernel criterion would put the whole split part in the Lie algebra of
the split component of the group, contradicting positive split rank.

For the integrable orbit function, use the quotient measure decomposition
of `CartanLeviQuotientMeasure`. The case in which the subgroup fails to
centralize the representative is zero by the definition of the orbit function.
Otherwise smoothness gives continuity. The Levi Cartan is compact and we use
a compatible measure on its quotient. Up to a scalar the integral pulls back
to this quotient times the nilradical group and the maximal compact group.
Fubini puts the nilradical variable innermost. For each Levi representative
and compact element the integrand is
\(f(k^{-1} n^{-1} z n k)\), with \(z\) a Levi conjugate of the original
regular Cartan element. Regularity makes the linear Lang map for \(z^{-1}\)
injective, also after Levi conjugation. Lang substitution and invariance under
inversion on the nilradical group reduce the integral, up to a nonzero factor,
to the constant term of \(n\mapsto f(k^{-1} n z k)\). This vanishes by
cuspidality. No uniform integrability of a family of translated constant terms
is needed.
