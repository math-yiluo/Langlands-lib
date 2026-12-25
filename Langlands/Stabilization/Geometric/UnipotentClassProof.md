# Unipotent representatives and the local class of their unipotent factor

`unipotentClass` proves `UnipotentClassStatement`. The comparison concerns
the indices and weights in J. Arthur, *A stable trace formula I. General
expansions*, §2, pp. 26–29, (2.4) and (2.6).

Write $x=su$ in component $i$. For a unipotent orbital label the semisimple
class is the identity modulo the central torus. Translating by the inverse
of a local central lift of $s$ therefore places $u$ in the original orbit
(`factor_mem`).

For equal labels, `unipotentUnitFibre` gives equality of the global components
and a conjugator in the central height domain taking the first unipotent
factor to the second. Conversely, if the components agree and the factors
are conjugate in the full local product, `heightConjugacy` replaces the
conjugator by an element of the height domain inducing exactly the same
inner automorphism. The two factors then lie in a common orbit.
`OrbitalClass.eq_orbit_of_mem` identifies the two orbits and thus their
labels. `tagged_conjugate_iff` carries out the comparison with the dependent
pair of a component and a conjugacy class in that component.

By `rationalUnipotentOrbit`, $s$ comes from a rational central unit.
`centralUnitWeight` gives the isomorphism from its neutral centralizer to
the ambient component, the value one of the semisimple weight, and order
one for every subgroup of the rational component group. To check
ellipticity of $s$ (`elliptic_of_neutral_iso`), transport a split
component of the ambient group back along the isomorphism. Its
maximality follows by composing any competing central split torus with
the isomorphism. `RationalOrbit.mem_Γell` turns ellipticity of $s$ into
ellipticity of the orbital label. `rationalTorusFibre` gives
triviality of the central stabilizer of the rational semisimple class,
and `RationalOrbit.admissibleΓ_of_unip` supplies admissibility.

Finally `unipotentBounded` and the local unipotence conclusions give
`RationalOrbit.ofUnipotent` for $u$. Its orbit agrees with that of $x$
by the membership argument above. The equivalence for the full outside
level test follows for each conjugator from `rationalUnipotentOrbit`,
then by existential quantification. The proof makes no assertion that
this full test is always true.
