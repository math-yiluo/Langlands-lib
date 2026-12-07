# Restricted supercuspidal descent by the twisted trace formula

Module `Langlands.Automorphic.Unramified.RestrictedCyclicWeakBaseChangeSupercuspidalProof`,
namespace `Langlands.Automorphic.Unramified`.

The module proves the two propositions of
`Langlands.Automorphic.Unramified.RestrictedCyclicWeakBaseChangeSupercuspidalStatement`
([statement](RestrictedCyclicWeakBaseChangeSupercuspidalStatement.md)) with all four universe
parameters `uF uE uV uW` free:

- `restrictedCyclicWeakBaseChangeSupercuspidal :
  RestrictedCyclicWeakBaseChangeSupercuspidalStatement.{uF, uE, uV, uW}`;
- `restrictedCyclicWeakBaseChangeSupercuspidalTC :
  RestrictedCyclicWeakBaseChangeSupercuspidalTCStatement.{uF, uE, uV, uW}`.

In words: let `E/F` be a cyclic extension of number fields of prime degree, unramified at the
infinite places, and let `v ≠ v'` be finite places of `F`, each with a single place `w`, `w'` of
`E` above it. If a cuspidal class over `F` with unitary central character has a cuspidal weak
base change to `E` whose components at `w` and at `w'` are supercuspidal, then the class is
supercuspidal at `v`. The second theorem is the same statement over a totally complex `F`,
where the condition at the infinite places is omitted.

The proof goes through the comparison of the simple trace formula with its twisted form
(Arthur–Clozel 1989, Chapter 1, §6.3; Henniart–Lemaire 2011, II.6.3–II.6.13), which gives an
identity between the twisted character at `w` and the character at `v` on elliptic test
functions. A local rigidity argument then identifies the component at `v`.

## The Lean proof

Each theorem is a single term. It applies a reduction of
`Langlands.Automorphic.Unramified.RestrictedCyclicWeakBaseChangeSupercuspidalReduction`
to two Library theorems, at the universes shown.

1. `restrictedCyclicWeakBaseChangeSupercuspidal_of_ellipticTraceIdentity.{uF, uE, uV, uW}`,
   or its TC form `restrictedCyclicWeakBaseChangeSupercuspidalTC_of_ellipticTraceIdentity`,
   derives the target from two hypotheses
   ([reduction](RestrictedCyclicWeakBaseChangeSupercuspidalReduction.md)).
2. The first hypothesis, `TraceFormula.CyclicBaseChangeEllipticTraceIdentityStatement.{uF, uE,
   uV, uW}`, is supplied by `TraceFormula.cyclicBaseChangeEllipticTraceIdentity.{uF, uE, uV, uW}`
   ([proof](../../TraceFormula/CyclicBaseChangeEllipticTraceIdentityProof.md),
   [statement](../../TraceFormula/CyclicBaseChangeEllipticTraceIdentityStatement.md)).
   This is the elliptic twisted trace identity at a place with a single place above it. Its
   Library proof compares the simple trace formula with its twisted form through a spherical
   comparison at `v`. Among its inputs are global matching of orbital integrals, the
   fundamental lemma, recovery of cuspidal constituents from Euler factors and the cusp-form
   matching at `v'`. The proof also uses the cyclic cuspidal fibre theorem
   `cyclicCuspidalFiber` ([proof](CyclicCuspidalFiberProof.md); Arthur–Clozel 1989, Chapter III,
   Theorem 3.1) and the elliptic nonvanishing of twisted supercuspidal characters,
   `BaseChange.twistedSupercuspidalEllipticNonvanishing`.
3. The second hypothesis, `BaseChange.CuspidalSigmaLiftExistenceStatement.{uF, uE, uF, uE}`, is
   supplied by `BaseChange.cuspidalSigmaLiftExistence.{uF, uE, uF, uE}`
   ([proof](../../BaseChange/CuspidalSigmaLiftExistenceProof.md),
   [statement](../../BaseChange/CuspidalSigmaLiftExistenceStatement.md)). This is the local
   descent of σ-stable supercuspidal representations (Henniart–Lemaire 2011, II.4.12,
   Remarque).

The reduction carries out the following steps; its Markdown gives them in detail.

- It transports the global identity from `F_v ⊗_F E` to the completion `E_w` through the
  isomorphism of the Library's `uniquePlaceTensorEquiv` at the unique place `w` above `v`.
- The local step `BaseChange.isSupercuspidal_of_ellipticTwistedTraceIdentity`
  ([local descent](../../BaseChange/EllipticTraceIdentityLocalDescent.md)) uses the σ-lift
  existence theorem to obtain a supercuspidal representation `π₀` of `GL_{r+1}(F_v)` of which
  the component at `w` is a σ-lift, with the same σ-intertwiner as the identity. Comparing the
  two identities, by `BaseChange.ellipticNormCriterion` and `BaseChange.ellipticTransfer`,
  shows that the characters of the component at `v` and of `π₀` are proportional on regular
  elliptic test functions whose support has determinants in the norm group. Then
  `BaseChange.ellipticTraceRigidity` ([elliptic trace rigidity](../../BaseChange/EllipticTraceRigidity.md))
  shows that the component at `v` is equivalent to the twist of `π₀` by a character of the
  determinant trivial on the norm group, so it is supercuspidal.
- Over a totally complex `F` every infinite place of `E` lies over a complex place of `F`, so
  it is unramified (Mathlib's `NumberField.InfinitePlace.isUnramified_iff`). This supplies the
  instance `IsUnramifiedAtInfinitePlaces F E` and gives the TC form from the general one.

## Excluded inputs

The proof does not use the unrestricted descent `CyclicWeakBaseChangeSupercuspidalStatement`
or its TC form, `CyclicStrongBaseChangeSupportStatement`, the statements
`CyclicStableDescentStatement`, `CyclicRegularInductionStatement` and
`CyclicRegularOrbitLiftStatement` with their TC forms, an invariant trace formula, or another
proof of the restricted descent. This was checked by a scan of all constants in the types and
values reachable from the two theorems: none of these statements and no other constant of the
restricted descent family occurs. The reduction module imports
`Langlands.Automorphic.Unramified.CyclicInductionSupercuspidalReduction` for lemmas on Galois
generators, cyclic completions and local realizations. The excluded statements defined in the
modules it imports do not occur among the constants reached by the scan.

## Sources

- J. Arthur and L. Clozel, *Simple algebras, base change, and the advanced theory of the trace
  formula*, Annals of Mathematics Studies 120 (1989), Chapter 1, §6.3, printed pp. 54–57, and
  Chapter III, Theorem 3.1, printed p. 201.
- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. SMF 124 (2011), II.4.12, Remarque, printed p. 97, and
  II.6.3–II.6.13, printed pp. 119–130.
