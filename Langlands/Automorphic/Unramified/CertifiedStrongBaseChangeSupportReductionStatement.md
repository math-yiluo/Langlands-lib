# B5 and B6 from strong cyclic base change, given certified local cyclic base change

Module `Langlands.Automorphic.Unramified.CertifiedStrongBaseChangeSupportReductionStatement`,
namespace `Langlands.Automorphic.Unramified`. The module contains four proposition
definitions. Each is an implication whose premise is one instantiation of
`Langlands.BaseChange.CertifiedLocalCyclicBaseChangeStatement` and whose conclusion is one of
the reductions of B5 and B6 to strong cyclic base change on support:

| Declaration | Universe parameters | Premise | Conclusion |
| --- | --- | --- | --- |
| `CyclicWeakBaseChangeSupercuspidalCertifiedReductionStatement` | `uF uE uV uW` | `CertifiedLocalCyclicBaseChangeStatement.{uF, max uF uE}` | `CyclicWeakBaseChangeSupercuspidalReductionStatement.{uF, uE, uV, uW}` |
| `CyclicWeakBaseChangeSupercuspidalCertifiedReductionTCStatement` | `uF uE uV uW` | `CertifiedLocalCyclicBaseChangeStatement.{uF, max uF uE}` | `CyclicWeakBaseChangeSupercuspidalReductionTCStatement.{uF, uE, uV, uW}` |
| `TowerBaseChangeHeckeComponentCertifiedReductionStatement` | `uF uK uV uW` | `CertifiedLocalCyclicBaseChangeStatement.{uK, uK}` | `TowerBaseChangeHeckeComponentReductionStatement.{uF, uK, uV, uW}` |
| `TowerBaseChangeHeckeComponentCertifiedReductionTCStatement` | `uF uK uV uW` | `CertifiedLocalCyclicBaseChangeStatement.{uK, uK}` | `TowerBaseChangeHeckeComponentReductionTCStatement.{uF, uK, uV, uW}` |

The universe parameters of each declaration are those of its conclusion, in the same order;
they are declared explicitly. Each definition is exactly the displayed implication: nothing is
added to the premise or to the conclusion. The module states these four implications and
proves none of them; it proves neither the premise nor any conclusion. No declaration refers
to another declaration of the module.

## The published propositions

All names below are published Library declarations; none is restated here.

- **The premise.** `Langlands.BaseChange.CertifiedLocalCyclicBaseChangeStatement.{uK, uV}`
  (module `Langlands.BaseChange.CertifiedLocalCyclicBaseChangeStatement`): for every prime `p`
  and every cyclic extension `M/L` of p-adic fields of prime degree
  (`Langlands.Henniart.Numerical.CyclicPrimeStep.{uK} p`) there is a local base-change map `Ch`
  on supercuspidal classes (`CyclicBaseChangeMap.{uK, uV}`) that satisfies the weak clauses
  (W1)–(W4) of local cyclic base change (`Numerical.IsWeakCyclicBaseChange`, input (I3)) and is
  certified by σ-lifts on supercuspidal classes (`IsSigmaLiftOnSupercuspidals`) for every
  `σ ≠ 1` in `Gal(M/L)`. This is interface E2 in the certified form. Its first universe
  parameter is that of the p-adic fields, its second that of the supercuspidal classes.
- **The conclusions** (module
  `Langlands.Automorphic.Unramified.StrongBaseChangeSupportReductionStatement`). Each is an
  implication whose only premise is one instantiation of
  `CyclicStrongBaseChangeSupportStatement` (module
  `Langlands.Automorphic.Unramified.CyclicStrongBaseChangeSupportStatement`), the named
  external input derived from Arthur–Clozel 1989, Theorem III.5.1 (a weak lift between
  representations induced from cuspidal ones is a strong lift):
  - `CyclicWeakBaseChangeSupercuspidalReductionStatement.{uF, uE, uV, uW}`:
    `CyclicStrongBaseChangeSupportStatement.{uF, max uF uE, uF, uE, uV, uW}` implies B5,
    `CyclicWeakBaseChangeSupercuspidalStatement.{uF, uE, uV, uW}` (module
    `Langlands.Automorphic.Unramified.CyclicWeakBaseChangeSupercuspidalStatement`);
  - `CyclicWeakBaseChangeSupercuspidalReductionTCStatement.{uF, uE, uV, uW}`: the same premise
    implies `CyclicWeakBaseChangeSupercuspidalTCStatement.{uF, uE, uV, uW}`, the totally
    complex form of B5;
  - `TowerBaseChangeHeckeComponentReductionStatement.{uF, uK, uV, uW}`:
    `CyclicStrongBaseChangeSupportStatement.{uK, uK, uK, uK, uV, uW}` implies B6,
    `TowerBaseChangeHeckeComponentStatement.{uF, uK, uV, uW}` (module
    `Langlands.Automorphic.Unramified.TowerBaseChangeHeckeComponentStatement`);
  - `TowerBaseChangeHeckeComponentReductionTCStatement.{uF, uK, uV, uW}`: the same premise
    implies `TowerBaseChangeHeckeComponentTCStatement.{uF, uK, uV, uW}`, the totally complex
    form of B6.

## The statements in words

1. `CyclicWeakBaseChangeSupercuspidalCertifiedReductionStatement.{uF, uE, uV, uW}`: if every
   cyclic prime-degree step of p-adic fields with carriers in `Type uF` has a local base-change
   map on supercuspidal classes at the level `max uF uE` that satisfies (W1)–(W4) and is
   certified by σ-lifts for every nonidentity `σ`, then strong cyclic base change on support
   (`CyclicStrongBaseChangeSupportStatement.{uF, max uF uE, uF, uE, uV, uW}`) implies B5
   (`CyclicWeakBaseChangeSupercuspidalStatement.{uF, uE, uV, uW}`).
2. `CyclicWeakBaseChangeSupercuspidalCertifiedReductionTCStatement.{uF, uE, uV, uW}`: under the
   same premise, the same instance of strong cyclic base change on support implies the totally
   complex form `CyclicWeakBaseChangeSupercuspidalTCStatement.{uF, uE, uV, uW}` of B5.
3. `TowerBaseChangeHeckeComponentCertifiedReductionStatement.{uF, uK, uV, uW}`: if every cyclic
   prime-degree step of p-adic fields with carriers in `Type uK` has a local base-change map on
   supercuspidal classes at the level `uK` that satisfies (W1)–(W4) and is certified by σ-lifts
   for every nonidentity `σ`, then strong cyclic base change on support
   (`CyclicStrongBaseChangeSupportStatement.{uK, uK, uK, uK, uV, uW}`) implies B6
   (`TowerBaseChangeHeckeComponentStatement.{uF, uK, uV, uW}`).
4. `TowerBaseChangeHeckeComponentCertifiedReductionTCStatement.{uF, uK, uV, uW}`: under the
   premise of 3, the same instance of strong cyclic base change on support implies the totally
   complex form `TowerBaseChangeHeckeComponentTCStatement.{uF, uK, uV, uW}` of B6.

Written out, each definition is a curried implication with two hypotheses, the certified
local statement and then strong cyclic base change on support. A proof of the premise at the
displayed levels turns each definition into the corresponding reduction of
`StrongBaseChangeSupportReductionStatement`.

## Universe levels

The premise is instantiated at the first two universe levels of the instance of
`CyclicStrongBaseChangeSupportStatement` in the conclusion, which are the levels of the local
fields and of the supercuspidal classes in its clause N′:

- for B5 and its totally complex form, the conclusion uses
  `CyclicStrongBaseChangeSupportStatement.{uF, max uF uE, uF, uE, uV, uW}`, so the premise is
  `CertifiedLocalCyclicBaseChangeStatement.{uF, max uF uE}`: p-adic fields in `Type uF` (the
  completion `F_v` itself can be the base of the local step) and supercuspidal classes at
  `max uF uE`, a universe that holds copies of local components of presentations over both
  `F` and `E`;
- for B6 and its totally complex form, the conclusion uses
  `CyclicStrongBaseChangeSupportStatement.{uK, uK, uK, uK, uV, uW}`, so the premise is
  `CertifiedLocalCyclicBaseChangeStatement.{uK, uK}`: p-adic fields and supercuspidal classes
  in the universe `uK` of the levels of the tower.

The reasons for these choices of the conclusion's instantiation are given in the section
*Universe instantiation* of the Markdown of `StrongBaseChangeSupportReductionStatement`. At
these levels a map supplied by the premise for a step `S` has exactly the type that the
hypothesis on `Ch` in clause N′ of the conclusion's premise requires, and the certification
property it carries is that hypothesis verbatim. The universe `uF` of the base field of the
tower does not occur in the premise of B6, as it does not occur in the instance of
`CyclicStrongBaseChangeSupportStatement`.

## Origin

In Arthur–Clozel, the global theorem (Chapter III, Theorem 5.1) and the local theory of base
change (Chapter I, §6) are used together: strong lifting at a place is defined through the
local lifting (Chapter III, Definitions 1.1–1.2). In the Library the global input,
`CyclicStrongBaseChangeSupportStatement`, does not contain any local map. Its clause N′, at a
finite place `v` with a single place `w` above it, applies to a local map `Ch` only under the
hypothesis that `Ch` is certified by σ-lifts for every `σ ≠ 1`, and then carries a
supercuspidal support `s` of the datum over `F` at `v` to the support `s.bind Ch` of the datum
over `E` at `w`. The derivations of B5 and B6 described in the section *Intended derivations*
of the Markdown of `StrongBaseChangeSupportReductionStatement` therefore need, at every local
step where N′ is used, a map certified by σ-lifts:

- in the derivation of B5, step 3 takes this map from
  `CertifiedLocalCyclicBaseChangeStatement.{uF, max uF uE}` for the step `E_w/F_v`, and step 7
  also uses its rank clause (W1);
- in the derivation of B6, step 2 takes one such map from
  `CertifiedLocalCyclicBaseChangeStatement.{uK, uK}` for each step of the tower, at the places
  below `w`, and uses it for both chains.

The local input enters these derivations only through these maps. The four definitions of
this module split the reductions of B5 and B6 to Arthur–Clozel III.5.1 at this input: they
make the certified local statement an explicit hypothesis, so that the global part of each
derivation is a statement of its own, independent of a proof of local cyclic base change of
prime degree. The intended proof of the premise, from the local σ-lift statements of
Henniart–Lemaire, is described in the Markdown of `CertifiedLocalCyclicBaseChangeStatement`.

The totally complex conclusions specialize the general ones to the extra instance
`[NumberField.IsTotallyComplex F]` at the same instantiation of
`CyclicStrongBaseChangeSupportStatement`. Hence the general implication 1 implies the totally
complex implication 2, and 3 implies 4, by forgetting the instance; the module proves neither
of these deductions, and the converses are not claimed.

## Sources

- J. Arthur and L. Clozel, *Simple algebras, base change, and the advanced theory of the trace
  formula*, Ann. of Math. Studies 120 (1989), source ID `arthur-clozel-1989-base-change` (PDF
  page = printed page + 14): Chapter III, Definitions 1.1–1.2 (weak and strong lifting),
  printed p. 199; Theorem 5.1 (strong lifting), printed pp. 212–213. Chapter I, §6:
  Definition 6.1 and Theorem 6.2 (local lifting), printed p. 51.
- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. SMF 124 (2011), source ID
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61` (PDF page =
  printed page + 8): II.2.7, printed p. 67, the σ-lift used by the certification of the local
  maps.
- Operator note `operator-external-inputs-plan-2026-11-16` (*Formalizing the large external
  inputs of the local Langlands correspondence for GL_n*, 16 November 2026, file
  `external-inputs-plan.tex`): Section 4.6, the interface paragraph (TeX lines 730–737), where
  B5 and B6 follow from III.5.1 together with E2.
