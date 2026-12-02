# The singleton branch of Proposition 4.8 with restricted cyclic stable descent

Module `Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicSingletonBranchStatement`,
namespace `Langlands.Global.Harris`. Universes `uF` (the local field of the problem) and
`uV` (spectral presentations); the number fields of a `Proposition48Problem` are in `Type`.

The module contains two proposition definitions and proves nothing:

- `Proposition48RestrictedCyclicSingletonBranchStatement`, a new form of
  `Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchStatement`;
- `Proposition48RestrictedCyclicSupercuspidalDescentSingletonBranchStatement`, a new form of
  `Proposition48ExactStabilizerMultiplicitySingletonBranchStatement`.

Both published statements are in the module `HarrisProposition48MultiplicityStatement`; they
are unchanged.

## The singleton branch and what changes

The singleton branch is the case of the induction for Harris (1998), Proposition 4.8 (proof,
printed p. 203) in which a cyclic step `D/E` of prime degree `q` has a single Mackey class
(`Nat.card (Q.MackeyIndex D) = 1`): the constituent over `D` is stable under `Gal(D/E)` and
the representation over `E` is obtained from it by cyclic descent.

Each new statement is the published one with exactly one change: the fourth premise
`CyclicStableDescentStatement.{0, 0, uV, uV}` (Arthur–Clozel, Lemma III.6.3; in prime
degree Theorem III.4.2(d)) is replaced by its restricted form
`RestrictedCyclicStableDescentStatement.{0, 0, uV, uV}` (module
`Langlands.Automorphic.Unramified.RestrictedCyclicStableDescentStatement`).

The unrestricted statement applies to every cyclic extension `E/F` of number fields, with a
chosen generator of `Gal(E/F)` and a character with norm kernel, and to every cuspidal class
over `E` with unitary central character that is stable under the generator. It gives a
cuspidal descent, all twists of it by the powers of the character, the description of all
descents as these twists, and their distinctness. The restricted statement asks for CM fields
`F ⊆ E` with `E/F` Galois of prime degree, a finite place `v₀` of `F` different from its
complex conjugate, with a single place `w₀` of `E` above `v₀` and a single place `wc` above
its conjugate, and a cuspidal realization over `E` with unitary central character, with
supercuspidal components at `w₀` and at `wc`, stable under every element of `Gal(E/F)`; it
gives only the existence of a cuspidal descent of the same rank.

The other premises are, in order: Harris's Theorem 1.2 with multiplicity
(`Harris1998Theorem12CuspidalMultiplicityStatement.{0, uV, uV}`),
`CuspidalSpectralRigidityStatement.{0, uV}`, `Proposition48IsobaricInvarianceStatement.{uV}`,
then, after the restricted descent,

- for `Proposition48RestrictedCyclicSingletonBranchStatement`, the restricted supercuspidal
  descent `RestrictedCyclicWeakBaseChangeSupercuspidalStatement.{0, 0, uV, uV}` (B5r);
- for `Proposition48RestrictedCyclicSupercuspidalDescentSingletonBranchStatement`, the
  supercuspidal descent `CyclicWeakBaseChangeSupercuspidalStatement.{0, 0, uV, uV}` (B5);

and in both `RestrictedCyclicWeakBaseChangeComplexPlaceStatement.{0, 0, uV, uV}` and
`CuspidalComplexParameterBridgeTCStatement.{0}`.

The body is that of the published statements: for a problem `Q` and an intermediate field `D`
of `Q.L/Q.E` with `Q.IsAuxiliaryExactStabilizerValid`, `Q.IsSpaced`, `Q.IsPrimeCyclicStep D`,
`Nat.card (Q.MackeyIndex D) = 1`, and for every `a : Q.L ≃ₐ[Q.E] Q.L` an untwisted solution
with induced complex-place parameters of a child problem of `Q` at `D` and `a` (the seven
clauses of the published statement), `Q` has a solution with induced complex-place
parameters (`Q.HasParameterSolution`).

## Where the published forms are used, and what is known at the descent

In the published assembly `proposition48ExactStabilizerRestrictedMultiplicityReduction`
(`Langlands/Global/Arithmetic/HarrisProposition48ExactStabilizerRestrictedMultiplicityReductionProof.lean`)
the restricted singleton branch is applied, with its seven premises supplied from the inputs,
in the branch hypothesis of the one-place induction
`Proposition48Problem.hasParameterSolution_of_isAuxiliaryExactStabilizerValid_of_isSpaced`,
in the case of one Mackey class. `proposition48ExactStabilizerMultiplicityReduction`
(`HarrisProposition48ExactStabilizerMultiplicityReductionProof.lean`) turns the singleton
branch with B5 into the restricted one by
`proposition48ExactStabilizerRestrictedMultiplicitySingletonBranch_of_singletonBranch`, given
B5. The two new forms are meant for the same places, with the restricted descent among the
inputs.

`HarrisProposition48ExactStabilizerMultiplicitySingletonReductionStatement` defines
`Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchReductionStatement` and its
totally complex companion. Each states that the regular-highest-weight and descent-selection
interfaces imply the corresponding B5r singleton branch with unrestricted cyclic stable
descent. The second interface, the descent step
`Proposition48MultiplicitySingletonDescentSelectionTCStatement`, takes the totally complex
form of the unrestricted descent. The Library applies the descent
step in `proposition48MultiplicitySingletonBranchTCReduction`
(`HarrisProposition48MultiplicitySingletonReductionTCProof.lean`, its step 7), the proof of
the reduction of the totally complex singleton branch with multiplicity under one-place
validity (`Proposition48MultiplicitySingletonBranchTCStatement`), to the class `T₀` over `D`,
the transport of the solution of the child problem of the trivial double coset. The Markdown
of the exact-stabilizer reduction statement describes the same route. At that point the proof
has every hypothesis of the restricted descent for `T₀`: `Q.E` and `D`
are CM fields and `D/Q.E` is Galois of prime degree; `Q.Ps.v` differs from its complex
conjugate; `w₀` and `wc` are the only places of `D` above `Q.Ps.v` and above its conjugate;
`T₀` has unitary central character, supercuspidal components at `w₀` and `wc`, and is stable
under `Gal(D/Q.E)` (`hne`, `huniq`, `huniqc`, `hT₀u`, `hT₀sc`, `hT₀scc`, `hT₀stable` there).
The Markdown of `RestrictedCyclicStableDescentStatement` lists these facts with their sources
and the two Lean proofs that call the unrestricted descent. The descent step itself does not
have the two supercuspidality facts among its hypotheses, so the new branches do not follow
from the published interfaces with the restricted descent: a proof along that route needs a
form of the descent step with the supercuspidality of its class at `w₀` and at `wc` among the
hypotheses. This module states no such form.

## Sources

M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field, n < p*,
Invent. Math. 134 (1998), 177–210: Proposition 4.8, printed p. 201, and its proof, printed
pp. 201–203. On p. 203, when the set of Mackey classes over the intermediate field is a
singleton, the representation over that field "is already cuspidal and has `q` distinct
descents to cuspidal automorphic representations" over the base. The auxiliary places have a
single place above them in every field of the tower (p. 200).

J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula* (1989), Chapter III: Theorem 4.2(d), printed p. 202, and Lemma 6.3, printed
p. 217 (cyclic descent of a Galois-stable cuspidal representation).

The statements are derived from these: they are the singleton case of Harris's induction
step in the Library's formulation with child problems, exact stabilizers (Harris's
condition (4.12), printed p. 204) and complex-place parameters, as in the published singleton
branches, with the descent input in the restricted form.
