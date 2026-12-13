# Orthogonality to the principal idèles

The theorem `forall_ideleHilbertPairing_principalIdele_eq_one_iff` identifies
the annihilator of the principal idèles under the arithmetic Hilbert pairing
with \(K^\times(\mathbb A_K^\times)^n\). This is the self-orthogonality of the
principal image modulo powers, as in Weil, *Basic Number Theory*, Chapter XIII,
§5, Proposition 8.

`hilbert_kummer_character` verifies `IsKummerArtinCharacter` for the pairing
against principal idèles. The forward implication then applies
`mem_principal_sup_powers_of_kummer` in
`Langlands.ClassFieldTheory.Global.Artin.KummerPowerCriterion`.
An idèle in the annihilator has inverse Artin automorphism fixing the generating
radicals of every full S-unit Kummer extension. The Hilbert–Artin comparison gives
this for each radical, and generation gives triviality of the Artin symbol.
The Kummer norm-range formula then gives, for each finite seed of places, a
representative of the class with local powers at the enlarged seed and at
infinity, and integral components elsewhere.

For a fixed seed, `mem_powerLocalUnit_of_hilbert_sUnit` obtains this norm
subgroup membership from the pairing with the units supported on the
enlarged seed. Each element of the full Kummer subgroup is such a unit times
an \(n\)-th power in \(K^\times\). The power factor pairs trivially, so the
pairing with the supported units suffices to determine the Artin action.

Extracting the prescribed roots gives a power times an everywhere integral
finite idèle that is \(1\) on the seed. The norms of the root classes agree,
since the integral factors have norm \(1\) and positive real numbers have unique
positive \(n\)-th roots. The power factors therefore belong to the compact
image of a translate of the norm-one subgroup. The integral factors that give
such a power factor and equal \(1\) on a given seed form a nonempty closed
subset of the compact group of integral finite idèles. Taking unions of seeds
gives the finite intersection property. An integral factor lying in every
subset is \(1\), so the original class is a power. Lifting a root of that class
gives a principal idèle times an idelic power. The reverse implication uses
Hilbert reciprocity and the exponent of the roots of unity.
