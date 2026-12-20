# Proof of the first derivative witness of AGIKMS Lemma 7.2.3 for a Jacquet spectrum

`Langlands.Endoscopy.CoTempered.firstWitness` proves
`Langlands.Endoscopy.CoTempered.FirstWitnessStatement.{u,g,r,i,o,w,v,a,ti,tj,tk}`
(module `Langlands.Endoscopy.CoTempered.FirstWitnessStatement`): the first step of the proof
of Lemma 7.2.3 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, p. 125, for the
derivative system `Y.system` of a Jacquet spectrum `Y`. Under the premises of the statement,
if the inducing representation `X.D.π₀` is not almost supercuspidal, then some block
`(ρ, l)` of `Y.param σ` with `l ≥ 2` has `Y.system.deriv ρ l σ ≠ none` whenever its
multiplicity is one.

## Route

The module proves two theorems.

1. `firstWitnessStatement_of_twist` derives `FirstWitnessStatement` from
   `Langlands.AllField.SupercuspidalUnitaryTwistStatement.{u,r}`: every irreducible
   supercuspidal smooth representation `ρ` of `GL_k(E)`, `k > 0`, is isomorphic to
   `ρ₀ ⊗ |det|_E^s` for an irreducible, supercuspidal, unitarizable `ρ₀` and a real `s`.
   Given the data and premises of the statement, the proof
   - substitutes the hypothesis `T.topology = t`, so that the topology of `E` is the one of
     the local field data `T`;
   - builds a `FirstWitnessRealization X E C Y.system σ` with
     `FirstWitnessRealization.ofSpectrum`. The premises of the statement are its clauses
     `param`, `aubert`, `casselman`, `goodParity` and `support`, the multiplicity-one
     `Top` hypothesis and `DetectsFirst`. The remaining clause `twist` is the twist
     statement applied to `E` and `T`, whose conclusion is unpacked and repacked into the
     form the `twist` clause states with `IsDetTwist`;
   - concludes with `firstDerivativeWitness`, which turns the realization and
     `¬IsAlmostSupercuspidal C X.D.π₀` into `FirstDerivativeWitness Y.system σ`.
2. `firstWitness` applies `firstWitnessStatement_of_twist` to the published proof
   `Langlands.AllField.supercuspidalUnitaryTwist` of the twist statement
   (module `Langlands.AllField.Representation.Unitary.SupercuspidalUnitaryTwistProof`).

The mathematical argument carried by `firstDerivativeWitness` (twist, Aubert duality,
Casselman's criterion, good parity, the first claim of Theorem C.4.3, and the
multiplicity-one derivative) is described in `FirstDerivative.md`; the passage from `Top`
and `DetectsFirst` to the derivative clause is described in `FirstWitnessSpectrum.md`.

## Axioms

`firstWitness` uses only `propext`, `Classical.choice` and `Quot.sound`.
