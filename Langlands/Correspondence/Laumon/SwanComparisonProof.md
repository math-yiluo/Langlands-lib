# Proof of `TransportedLadicSwanStatement`

This module proves `Langlands.Henniart.Laumon.TransportedLadicSwanStatement` of
`Langlands.Correspondence.Laumon.SwanComparison` as `transportedLadicSwan`, in the universes
`uK`, `uΩ`, `uW` of the statement and with no hypothesis beyond those of the statement.

For a nonarchimedean local field `K` with separable closure `Ω`, a prime `ℓ` different from the
residue characteristic, every `ι : PadicAlgCl ℓ →+* ℂ`, every irreducible ℓ-adic class `ρ` of
rank `k + 1` and every `s : ℕ`, the theorem gives the four clauses of the statement:

1. `LadicHasSwan K Ω ℓ ι ρ s` holds if and only if some representative `A` of `ρ` has
   Laumon's Swan conductor `ladicSwan (MonoidHom.id _) A = s` (Laumon 1987, (2.1.2.5), p. 152);
2. it holds if and only if every representative has `ladicSwan (MonoidHom.id _) A = s`;
3. it does not depend on `ι`;
4. it is unchanged by the twist `ladicUnramifiedTwist K Ω ℓ k χ` by every `χ` in
   `ladicUnramifiedCharacters K Ω ℓ`.

The module also proves `ladicHasSwan_unramifiedTwist_iff`, which is clause 4 stated on its own.

## Proof

Clauses 1 and 2 follow from `ladicHasSwan_iff_ladicSwan_eq` of
`Langlands.Correspondence.Laumon.LadicSwanRepresentative`, which states, for each single
representative `A` of `ρ`, that `LadicHasSwan K Ω ℓ ι ρ s ↔ ladicSwan (MonoidHom.id _) A = s`.
For clause 1 a representative is chosen from the quotient; for clause 2 every representative
satisfies the equivalence, and conversely the property for every representative gives it for
the chosen one. Both sides of the per-representative equivalence equal the rank times the
Galois last upper break `ladicGaloisLastBreak K Ω ℓ A`, so the equivalence includes the
unramified case: when inertia acts trivially the last break is `0`, Laumon's sum is `0`, and
the natural subtraction `a − (k + 1)` of `HasWeilSwan` is `0` because the Artin exponent is
then at most the rank.

Clause 3 is `ladicHasSwan_iff_of_embeddings` of
`Langlands.Correspondence.HenniartLadicGaloisLastBreak`, applied with the class transport
`Langlands.Henniart.ladicWeilTransport`: for both embeddings the predicate is equality of `s`
with the rank times the last break of the same representative, which involves no embedding.

For clause 4, if `A` represents `ρ` then the twist `FiniteRepresentation.twist χ A` represents
the twisted class, by `twistClassEquiv_classOf` and `ladicClassForget_unramifiedTwist`. By
`ladicHasSwan_iff_ladicGaloisLastBreak` both predicates are equalities of `s` with the rank
times a last break, and `ladicGaloisLastBreak_twist` shows that a character trivial on inertia,
as every element of `ladicUnramifiedCharacters` is, leaves the last break unchanged.

## Sources and route

The statement compares Laumon's `s(V)` of (2.1.2.5), p. 152, with the transported Swan exponent
of Henniart (1988), §§4.1–4.2, pp. 509–510, defined for irreducible classes through the natural
subtraction of §1.2, p. 498. The proof does not invoke Laumon's integrality theorem (2.1.2.6), and it reaches the
Artin exponents of finite inertia presentations only through
`hasWeilSwan_iff_eq_weilSwanConductor` of `Langlands.Correspondence.HenniartLocalWeilSwanBreak`:
the comparison passes through the last upper break of a representative, whose ℓ-adic and
complex threshold sets agree under restriction to the Weil group and extension of scalars
along `ι`.

The proof depends on `propext`, `Classical.choice` and `Quot.sound` only.
