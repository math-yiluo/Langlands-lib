# The standard Jacquet module detects nonzero Bernstein block objects

`bernsteinBlockJacquetFaithful` proves `BernsteinBlockJacquetFaithfulStatement`.
For the cuspidal datum defining the block, write `P = MN` for its standard
parabolic and `B` for the norm-kernel summand induction on `M(F)`. The
theorem gives a nonzero morphism from the transport of `B` to the normalized
Jacquet module `r_P^G X` of each nonzero block object `X`.

Choose an irreducible subquotient `A` of `X`. Its block membership puts its
inertial support in the specified class. The Jacquet quotient construction
`exists_related_jacquet_quotient_of_inertialSupport` uses Renard VI.5.2 to
find a cuspidal quotient of `r_Q^G A` for a standard datum inertia-related
to the original one. The transport of `B` to the Levi of `Q` maps
nontrivially to that quotient by compact induction reciprocity. The joint
special-compact basis gives projectivity of `B`, which transfers along
the Levi isomorphism and lifts the nonzero map to `r_Q^G A`.

By irreducible admissibility, the additive Hom comparison at `A` turns
the lift into a nonzero morphism from normalized induction along the
opposite of `Q`. The independence of induced progenerators identifies
that inducing object with `i_{P̄}^G B`. The additive Hom comparison for
`P` gives a nonzero morphism `B ⟶ r_P^G A`. Both comparisons use the
admissible representation `A`.

Exact Jacquet restriction makes `r_P^G A` a quotient of a subrepresentation
of `r_P^G X`. Projectivity of `B` lifts the map through the quotient, and
composition with the subrepresentation inclusion preserves nonvanishing.
The represented-to-literal Jacquet isomorphism identifies the two standard
Jacquet constructions on `M(F)`. Pullback along the inverse point
isomorphism and cancellation of the two pullbacks give the required map
on the literal standard Levi.

David Renard, *Représentations des groupes réductifs p-adiques*, French
edition dated 9 July 2026, VI.10.3 Proposition, printed p.209 / PDF p.215.
Registered source `renard-2026-representations-groupes-reductifs-padiques`,
SHA256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
[Exact statement](BernsteinBlockJacquetFaithfulStatement.md) ·
[Admissible Hom comparison](AdmissibleOppositeJacquetHom.md)
