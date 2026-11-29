# The length of an induced supercuspidal representation

`supercuspidalInductionLength` proves `SupercuspidalInductionLengthStatement`.
For an actual rational parabolic `P = MN` and an irreducible supercuspidal
`ρ` of `M(F)`, it bounds the `ℂ[G(F)]`-module length of `i_P^G ρ` by the
cardinality of `twistStabilizerDoubleCosets p l hp hl ρ`. A bound of at most
one implies irreducibility.

The proof uses `supercuspidalInductionLength_of_admissibility` with the
independence of induced progenerators, admissibility of irreducible
representations of `G(F)`, and Renard VI.5.2 on proper parabolic induction.
Write `B` for the norm-kernel summand induction obtained from an irreducible
constituent of the restriction of `ρ` to `⁰M(F)`. The joint special-compact
basis makes `B` projective, so `Hom(B, r_P^G −)` is exact.

Each irreducible subquotient `A` of `i_P^G ρ` has a simple Jacquet quotient
along a parabolic `Q` with Levi conjugate to `M`. The geometric filtration
identifies this quotient with a transported copy of `ρ` in the Jacquet
universe. The corresponding transport of `B` maps onto this quotient, and
projectivity lifts the map to `r_Q^G A`. Because `A` is admissible, the
opposite Jacquet Hom comparisons for `Q` and `P`, together with independence
for the two opposite inductions, give a nonzero map `B ⟶ r_P^G A`.

Exactness and this detection property send strict chains in `i_P^G ρ` to
strict chains of submodules in `Hom(B, r_P^G i_P^G ρ)`. The geometric
filtration for the pair `(P,P)` bounds the length of this Hom module. Each
grade contributes at most one, and it contributes only if its double coset
is in `twistStabilizerDoubleCosets`. The induction is nonzero, so the bound
by one gives length one.

David Renard, *Représentations des groupes réductifs p-adiques*, French
edition dated 9 July 2026, VI.10.3, Corollary, printed p.209 / PDF p.215.
Registered source `renard-2026-representations-groupes-reductifs-padiques`,
SHA256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
[Statement](SupercuspidalInductionLengthStatement.md) ·
[Length calculation](SupercuspidalInductionLengthReduction.md) ·
[Admissible Hom comparison](AdmissibleOppositeJacquetHom.md)
