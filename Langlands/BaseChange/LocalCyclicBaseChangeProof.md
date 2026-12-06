# Local cyclic base change of prime degree for supercuspidal classes (proof)

Module `Langlands.BaseChange.LocalCyclicBaseChangeProof`, namespace `Langlands.Henniart`.
The theorem

```lean
theorem localCyclicBaseChange : LocalCyclicBaseChangeStatement.{uK, uV}
```

proves the proposition `Langlands.Henniart.LocalCyclicBaseChangeStatement` of module
`Langlands.Correspondence.HenniartCyclicBaseChange` at both of its universe parameters
`uK uV`, which are left free, with no hypotheses.

## The statement

For every prime `p` and every cyclic step `S : Numerical.CyclicPrimeStep.{uK} p` (a cyclic
extension `E/F` of p-adic fields of prime degree) there is a map
`Ch : Numerical.CyclicBaseChangeMap.{uK, uV} S`, sending each supercuspidal class of
`GL_{k+1}(F)` to a multiset of supercuspidal classes over `E`, with
`Numerical.IsWeakCyclicBaseChange S Ch`: the clauses (W1), (W2), (W3a)–(W3c) and (W4) of
that definition. This is input (I3) of the numerical LLC route note in the weak form of its
§7.1 item 6 (§6.4, Theorem `thm:BC`), the local base change of Henniart–Lemaire 2011,
II.4.6–II.4.8 and II.4.12, restricted to supercuspidal classes.

## The proof

The theorem `Langlands.BaseChange.localCyclicBaseChangeReduction` (module
`Langlands.BaseChange.LocalCyclicBaseChangeReductionProof`) proves
`LocalCyclicBaseChangeReductionStatement.{uK, uV}`: the conclusion follows from seven local
σ-lift statements, each taken with every field universe `uK` and every
representation-space universe `uV`. The proof is one application of that theorem to proofs
of the seven premises; it contains no other argument. Four premises are published theorems,
used directly; the other three are obtained by applying published reductions to published
theorems.

| # | Premise | Proof used |
| --- | --- | --- |
| 1 | `SigmaLiftUniquenessStatement.{uK, uK, uV, uV, uV}` | `sigmaLiftUniqueness` (module `Langlands.BaseChange.SigmaLiftUniqueness`) |
| 2 | `SigmaLiftTwistStatement.{uK, uK, uV, uV}` | `sigmaLiftTwist` (module `Langlands.BaseChange.SigmaLiftTwistProof`) |
| 3 | `DiscreteSeriesSigmaLiftStatement.{uK, uK, uV, uV}` | `discreteSeriesSigmaLift_of_globalization_and_elliptic_criterion`, see below |
| 4 | `SigmaLiftFibreStatement.{uK, uK, uV, uV, uV}` | `sigmaLiftFibre_of_ellipticTraceSeparation`, see below |
| 5 | `CuspidalSigmaLiftStructureStatement.{uK, uK, uV, uV}` | `cuspidalSigmaLiftStructure_from_selfPair`, see below |
| 6 | `CuspidalSigmaLiftExistenceStatement.{uK, uK, uV, uV}` | `cuspidalSigmaLiftExistence` (module `Langlands.BaseChange.CuspidalSigmaLiftExistenceProof`) |
| 7 | `CuspidalSigmaLiftConductorStatement.{uK, uK, uV, uV}` | `cuspidalSigmaLiftConductor` (module `Langlands.BaseChange.CuspidalSigmaLiftConductor`) |

All declarations named here are in the namespace `Langlands.BaseChange` except the two
global theorems of `Langlands.TraceFormula` used for premise 3.

**Premise 3** (existence of σ-lifts of essentially square-integrable representations,
Henniart–Lemaire II.4.6–II.4.7). The theorem
`discreteSeriesSigmaLift_of_globalization_and_elliptic_criterion` (module
`Langlands.BaseChange.DiscreteSeriesSigmaLiftReduction`), at the universes
`{uK, uK, uV, uV}`, derives it from four inputs:

- `Langlands.TraceFormula.generalLinearDiscreteSeriesGlobalizationOfTwisted` (module
  `Langlands.TraceFormula.GeneralLinearDiscreteSeriesGlobalizationOfTwisted`), globalization
  of a discrete series of `GL_n` over a number field, at universes `{0, uV, 0}`;
- `Langlands.TraceFormula.cuspidalCyclicBaseChangeLiftAnyDegree` (module
  `Langlands.TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeProof`), global cuspidal cyclic
  base change of any degree, at universes `{0, 0, 0}`;
- `ellipticDiscreteTraceSeparation` (module
  `Langlands.BaseChange.EllipticDiscreteTraceSeparationProof`), finite elliptic trace
  separation, at universes `{uK, uK, uV, uV}`;
- `genericSigmaEllipticDiscrete` (module `Langlands.BaseChange.GenericSigmaEllipticDiscreteProof`),
  the generic σ-elliptic criterion for σ-discrete series, at universes `{uK, uK, uV}`.

The universes `{0, uV, 0}` and `{0, 0, 0}` of the two global inputs, with number fields in
`Type`, are those fixed by `DiscreteSeriesSigmaLiftReductionStatement`: the globalization
statement takes local representations on spaces in `Type uV`, the universe of the
representations of `GL_n(F)` in premise 3.

**Premise 4** (the fibres of the σ-lift, Henniart–Lemaire II.4.8). The theorem
`sigmaLiftFibre_of_ellipticTraceSeparation` (module
`Langlands.BaseChange.SigmaLiftFibreReduction`), at the universes `{uK, uK, uV, uV, uV}`,
derives it from finite elliptic trace separation at `{uK, uK, max uV uV, uV}`, that is
`{uK, uK, uV, uV}`; the same proof `ellipticDiscreteTraceSeparation` is used.

**Premise 5** (the σ-lift of a supercuspidal representation, Henniart–Lemaire II.4.12). The
theorem `cuspidalSigmaLiftStructure_from_selfPair` (module
`Langlands.BaseChange.CuspidalSigmaLiftStructureFromSelfPair`), at the universes
`{uK, uK, uV, uV}`, derives it from premise 3 as just obtained, premise 1 (`sigmaLiftUniqueness`),
the σ-discrete orbit decomposition `sigmaDiscreteSeriesOrbitDecomposition` (module
`Langlands.BaseChange.SigmaDiscreteSeriesOrbitDecompositionProof`) at `{uK, uK, uV}`, and the
self-pair L-factor identity `sigmaLiftSelfPairLFactor` (module
`Langlands.BaseChange.SigmaLiftSelfPairLFactor`) at `{uK, uK, uV, uV}`.

In the Lean proof each premise is introduced by a `have` whose type is written with its
universes as in the table, and the published theorems are instantiated by unification with
these types. The final line is
`localCyclicBaseChangeReduction hUnique hTwist hDiscrete hFibre hStructure hExistence
hConductor`.

The proof uses no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

## Sources

- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. Soc. Math. Fr. 124 (2011), source ID
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61` (PDF page =
  printed page + 8): II.2.9, Remarques (2) and (4) (printed p. 70), II.4.6 and II.4.7
  (pp. 88–89), II.4.8 (p. 90), II.4.12, Proposition (p. 96) and Remarque (p. 97).
- The numerical LLC route note, source ID `operator-numerical-llc-route-2026-11-16`
  (file `numerical-LLC-route.tex`): §6.4, Theorem `thm:BC`, and §7.1 item 6.
