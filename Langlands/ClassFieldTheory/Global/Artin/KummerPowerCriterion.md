# Kummer characters and powers of idèle classes

Let `K` be a number field with a primitive root of order `n > 0`, and `a`
an idèle. `IsKummerArtinCharacter` specifies a homomorphism `χ` from `Kˣ`
to the `n`-th roots of unity by its value on each `b` with an `n`-th root
`β` in a finite abelian extension `E/K` in the universe of `K`. The value
is `kummerCharacter` at the inverse geometric Artin automorphism of `a`,
so its image in `E` is the quotient of the arithmetic conjugate of `β`
by `β`. This abstracts the action formula for the idelic Hilbert pairing.

For `n > 1`, `mem_powerLocalUnit_of_kummer` tests `χ` on the units
supported on `sUnitKummerNormSupport n seed`. Their products with `n`-th
powers have the same character values. If these values are trivial, the
Artin action fixes the generating radicals of the full S-unit Kummer
extension and hence the field. The global norm criterion and NYLL's
`fullSUnitKummerExtension_ideleClassNormRange_eq_powerLocalUnit` place
the class of `a` in the prescribed power and local unit subgroup.

`mem_principal_sup_powers_of_kummer` assumes triviality on all of `Kˣ`.
The case `n = 1` is immediate. Otherwise, for each finite seed of places,
choose local roots at the enlarged support and at infinity. This writes
the class as a power times an integral finite idèle trivial on the seed.
All root classes have the same absolute norm, since the integral factors
have norm one. The powers thus lie in the compact image of a translate
of the norm-one group by `IdeleClassGroup.normOneSubgroup_isCompact`.
The possible integral factors form closed nonempty subsets of the compact
group of integral finite idèles, directed by union of seeds. A common
factor is one at every place. Lift the resulting root class to obtain
a principal idèle times an `n`-th power.
