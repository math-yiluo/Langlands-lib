# Smooth Maschke theorem for compact groups over a field

`Langlands.Compact.SmoothMaschke.SmoothMaschkeStatement` concerns a compact
topological group `P`, a field `k`, and a representation `ρ` of `P` on a
`k`-vector space `V`. The hypothesis `Langlands.IsSmooth ρ` means that an
open subgroup fixes each vector, with the subgroup allowed to vary. The
field, group, space, and target of a surjection have independent universes.
No topology on the field or vector spaces is involved.

* If `ρ` is irreducible, `V` is finite-dimensional.
* If `V` is finite-dimensional, there is an open normal subgroup `N` such
  that `P/N` is finite and discrete, the canonical quotient map `q` is
  continuous and `ρ = τ.comp q` for some representation `τ` on `V`.
* Assume in addition `Langlands.Compact.InvertibleProOrder k P`, meaning
  that the order of every finite continuous discrete quotient is a unit in
  `k`. Then `IsSemisimpleModule k[P] ρ.asModule` holds, where `k[P]` denotes
  `MonoidAlgebra k P`. Each invariant subspace has an equivariant retraction,
  and each surjective intertwiner out of `ρ` has an equivariant section.
  The ambient space `V` may be infinite-dimensional.

The first two clauses hold in every characteristic. Compactness is enough
for open subgroups to have finite index, so Hausdorffness and total
disconnectedness can be omitted. In particular the theorem applies to
profinite groups. In characteristic zero `InvertibleProOrder.of_charZero`
gives the order hypothesis. In positive characteristic it suffices that no
finite continuous quotient have order divisible by the characteristic.
For example the cyclic group of order three with its discrete topology over
`𝔽₂` satisfies this condition.

## Mathematical origin

David Renard, *Représentations des groupes réductifs p-adiques*, French
version dated 9 July 2026, IV.1.1, Theorem (i)–(iii) and proof, printed
p. 88 (PDF p. 94, `renard-2026-representations-groupes-reductifs-padiques`,
SHA-256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`),
gives the complex smooth compact totally disconnected case. This statement
generalizes that argument. Clause (ii) there gives a trivial action of an
open normal subgroup, expressed here by actual quotient factorization.
In (iii) the finite-group step extends to the stated fields by Mathlib's
`RepresentationTheory.Maschke`. The splitting conclusions spell out
consequences of semisimplicity for actual intertwiners. The unitarity
assertion (iv) is outside the scope of this algebraic generalization.
