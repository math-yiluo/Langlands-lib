# The prime branch of Proposition 4.8 with restricted regular cyclic induction

Module `Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicPrimeBranchStatement`,
namespace `Langlands.Global.Harris`. Universes `uF` (the local field of the problem) and
`uV` (spectral presentations); the number fields of a `Proposition48Problem` are in `Type`.

The module contains one definition, one elementary theorem about it, and one proposition
definition:

- `Proposition48Problem.HasDistinctSupercuspidalMackeyComponents`, the distinctness of the
  Mackey components for constituents that are supercuspidal above the auxiliary conjugate
  pair;
- `Proposition48Problem.HasDistinctMackeyComponents.hasDistinctSupercuspidalMackeyComponents`:
  the published `HasDistinctMackeyComponents` implies it;
- `Proposition48RestrictedCyclicPrimeBranchStatement`, a new form of
  `Proposition48ExactStabilizerMultiplicityPrimeBranchStatement` (module
  `HarrisProposition48MultiplicityStatement`). It is not proved in this module.

The published statements are unchanged.

## The prime branch and what changes

The prime branch is the case of the induction for Harris (1998), Proposition 4.8 (proof,
printed p. 203) in which the Mackey classes of a cyclic step `D/E` of prime degree `q`
form a principal homogeneous space under `Gal(D/E)`: the constituent over `D` of a base
point is induced to `E` by Arthur–Clozel, Lemma III.6.4.

`Proposition48RestrictedCyclicPrimeBranchStatement` is
`Proposition48ExactStabilizerMultiplicityPrimeBranchStatement` with three changes.

1. The premise `CyclicRegularInductionStatement.{0, 0, uV, uV}` (regular cyclic
   induction from a cuspidal class with unitary central character that is fixed by no
   nonidentity element of the cyclic Galois group) is replaced by
   `RestrictedCyclicRegularInductionStatement.{0, 0, uV, uV}` (module
   `Langlands.Automorphic.Unramified.RestrictedCyclicRegularInductionStatement`): the same
   induction over a CM base in prime degree, for a class fixed by no nonidentity element
   of the Galois group that is supercuspidal at the two places above a conjugate pair of
   places with a single place above each, that has, for every nonidentity element, a
   conjugate whose component at the designated one of these places is supercuspidal and
   not isomorphic to the component of the class there, and that is a weak automorphic
   induction of a unitary Hecke character; with the existence of the induced class and
   the weak induction relation as only conclusion.
2. The premise `CyclicRegularOrbitLiftStatement.{0, 0, uV, uV}` is removed. The published
   proof of the prime branch,
   `proposition48ExactStabilizerMultiplicityPrimeBranch` (module
   `HarrisProposition48ExactStabilizerMultiplicityPrimeBranchProof`), introduces it and
   does not use it.
3. The hypothesis `Q.HasDistinctMackeyComponents D` of the body is replaced by
   `Q.HasDistinctSupercuspidalMackeyComponents D`.

The remaining premises are, in order: Harris's Theorem 1.2 with multiplicity
(`Harris1998Theorem12CuspidalMultiplicityStatement.{0, uV, uV}`),
`CuspidalSpectralRigidityStatement.{0, uV}`, `Proposition48IsobaricInvarianceStatement.{uV}`,
then, after the restricted regular induction,
`CyclicWeakInductionSupercuspidalStatement.{0, 0, uV, uV}`,
`RestrictedCyclicWeakBaseChangeComplexPlaceStatement.{0, 0, uV, uV}` and
`CuspidalComplexParameterBridgeTCStatement.{0}`. The body is: for a problem `Q` and an
intermediate field `D` of `Q.L/Q.E` with `Q.IsAuxiliaryExactStabilizerValid`, `Q.IsSpaced`,
`Q.IsPrimeCyclicStep D`, `Nat.card (Q.MackeyIndex D) = Module.finrank Q.E D`,
`Q.HasDistinctSupercuspidalMackeyComponents D`, and for every `a : Q.L ≃ₐ[Q.E] Q.L` an
untwisted solution with induced complex-place parameters of a child problem of `Q` at `D`
and `a` (the seven clauses of the published statement, unchanged), `Q` has a solution with
induced complex-place parameters (`Q.HasParameterSolution`).

## The distinctness predicate

`Q.HasDistinctSupercuspidalMackeyComponents D` says: for `a`, `a'` in different double
cosets of `Gal(L/D) \ Gal(L/E) / Gal(L/E')`, cuspidal realizations `T`, `U` over `D` of the
same rank with unitary central characters that are Mackey constituents of `a` and of `a'`
(`Q.IsMackeyConstituent`: weak automorphic inductions of the Mackey characters), a place
`w` of `D` above `Q.Ps.v` and a place `wc` of `D` above the complex conjugate
`conjPlace Q.E Q.Ps.v`, if

- `T.isoClass` and `U.isoClass` have supercuspidal components at `wc`, and
- `P`, `P'` are spectral presentations of `T`, `U` whose local components at `w` are
  supercuspidal,

then the components of `P` and `P'` at `w` are not isomorphic.

It is the published `HasDistinctMackeyComponents` with the four supercuspidality
hypotheses added, so it follows from it; this is the theorem
`HasDistinctMackeyComponents.hasDistinctSupercuspidalMackeyComponents`. The weaker
predicate is the one that a comparison of local components restricted to classes
supercuspidal at the conjugate pair can establish, and it is enough for the prime branch,
for the reason given next.

## Why the weaker predicate and the restricted induction suffice

The published argument is `proposition48ExactStabilizerPrimeBranch_of_inputs` (module
`HarrisProposition48ExactStabilizerPrimeBranchReductionProof`). It uses
`HasDistinctMackeyComponents` twice, and regular cyclic induction once.

- The class `T₀` over `D` is the transport of the solution of the child problem of the
  trivial double coset. That solution is conjugate self-dual and supercuspidal at the
  auxiliary place of the child, so `T₀` has unitary central character and is
  supercuspidal at the place `w₀` of `D` above `Q.Ps.v` and at the place `wc` above its
  complex conjugate (`hT₀u`, `hT₀sc`, `hT₀scc` in that proof), and `T₀` is a Mackey
  constituent of the trivial double coset (`hT₀mc`).
- First use (step 4, `hns`): `T₀` is stable under no `σ ≠ 1` of `Gal(D/E)`. The
  predicate is applied to `T₀` and `T₀`, as constituents of two different double cosets,
  with one presentation `P` whose component at `w₀` is supercuspidal.
- Second use (step 8): the conjugate `U` of `T₀` by a nontrivial element is separated
  from `T₀` at `w₀`. `U` is an arithmetic transport of `T₀` by an automorphism of `D`
  over `E`, which fixes `w₀` and `wc` because each is the only place above its place of
  `E`; so `U` is supercuspidal at both places.
- Regular cyclic induction (step 5) is applied to `T₀`, over the CM field `Q.E`, in the
  prime degree `[D : E]`. Each hypothesis of the restricted statement is one of the facts
  above; the Markdown of `RestrictedCyclicRegularInductionStatement` lists them one by
  one. Only the induced class and the weak induction relation are used.

In both uses of distinctness the two constituents are supercuspidal at `w₀` and at `wc`,
so the four added hypotheses are available.

## Sources

M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field, n < p*,
Invent. Math. 134 (1998), 177–210: Proposition 4.8, printed p. 201, and its proof,
printed pp. 201–203. On p. 203, in the case where the set of Mackey classes has `q`
elements, the constituents are the conjugates of one of them, the representation over
`E` is its automorphic induction, "the unique automorphic representation of `GL(n, E)`
that base changes to" their sum, by Lemma III.6.4 of Arthur–Clozel, and the local
components of the conjugates at the auxiliary place are all distinct supercuspidal
representations. The auxiliary places are divisible by exactly one prime of the Galois
closure (p. 200).

J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula* (1989), Chapter III, Theorem 6.2 and Lemma 6.4, printed pp. 215–217.

G. Henniart, *Sur la conjecture de Langlands locale pour GL_n*, J. Théor. Nombres
Bordeaux 13 (2001), §5.9, printed pp. 180–181: the passage from one field of the tower
to the next by automorphic induction in a cyclic extension, and §5.5, printed
pp. 178–179, for the theorem with multiplicity that stands in the place of Harris's
Theorem 1.2.

The statement is derived from these: it is the prime case of Harris's induction step in
the Library's formulation with child problems, exact stabilizers (Harris's condition
(4.12), printed p. 204) and complex-place parameters, as in the published
`Proposition48ExactStabilizerMultiplicityPrimeBranchStatement`.
