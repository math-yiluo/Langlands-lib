# Descent of σ-discrete series from the regular descent

The module `Langlands.BaseChange.SigmaDiscreteDescentReduction` states and proves that the
descent of σ-discrete series on regular test functions implies the descent of σ-discrete
series.

## Statement

`SigmaDiscreteDescentFromRegularDescentStatement.{u, v, uV, uW}` is the implication

`SigmaDiscreteRegularDescentStatement.{u, v, uV, uW} → SigmaDiscreteDescentStatement.{u, v, uV, uW}`.

The universes are those of the base field `F` (`u`), of the extension field `E` (`v`), of the
space `V` of the descended representation of `GL_n(F)` (`uV`) and of the space `W` of the
σ-discrete series of `GL_n(E)` (`uW`). Both propositions are in the Library and have the same
binders: a nonarchimedean local field `F` of characteristic zero, a field `E` that is an
`F`-algebra with its module topology, `σ : E ≃ₐ[F] E`, `l n : ℕ` with
`IsCyclicAlgebra σ l`, an admissible representation `ρ` of `GL_n(E)` on `W` that is a
σ-discrete series (`IsSigmaDiscreteSeries σ n ρ`), and an intertwiner
`A : SigmaIntertwiner σ n ρ`. Both conclude that there are an irreducible admissible
square-integrable representation `π` of `GL_n(F)` on some `V : Type uV` and a constant
`c : ℂ` such that

- `IsRegularSigmaLift σ l π hπ ρ hρ A c`, in `SigmaDiscreteRegularDescentStatement` (module
  `Langlands.BaseChange.SigmaDiscreteRegularDescentStatement`): `c ≠ 0` and
  `tr(ρ(φ) ∘ A) = c · tr π(f)` for all Haar measures and all concordant pairs `(φ, f)` with
  `φ` supported in the σ-regular set and `f` supported in the regular semisimple set and in
  `{g | det g ∈ N_{E/F}(E^×)}`;
- `IsSigmaLift σ l π hπ ρ hρ A c`, in `SigmaDiscreteDescentStatement` (module
  `Langlands.BaseChange.SigmaDiscreteDescentStatement`): the same identity for all
  concordant pairs.

The theorem `sigmaDiscreteDescentFromRegularDescent` proves the implication at all four
universe parameters.

## Proof

Assume `SigmaDiscreteRegularDescentStatement.{u, v, uV, uW}` and fix the data `F`, `E`, `σ`,
`l`, `n`, `hσ`, `ρ`, `hρ`, the σ-discrete-series hypothesis `hds` and `A`. The assumption
gives `V`, `π`, `hπ`, `c`, the irreducibility of `π`, its square-integrability and
`IsRegularSigmaLift σ l π hπ ρ hρ A c`. The proof returns the same `V`, `π`, `hπ`, `c` and
the first two properties. The remaining `IsSigmaLift σ l π hπ ρ hρ A c` comes from
`regularSigmaLiftUpgrade` (module `Langlands.BaseChange.RegularSigmaLiftUpgradeProof`),
which proves `RegularSigmaLiftUpgradeStatement`. It is applied to irreducible `π` and `ρ`;
`ρ` is irreducible by the second component `hds.2.1` of `IsSigmaDiscreteSeries`. Its eight
premises are discharged by theorems of the Library:

1. `TwistedCharacterRegularValuesStatement.{u, u, uV}` and
2. `TwistedCharacterRegularValuesStatement.{u, v, uW}`: `twistedCharacterRegularValues`
   (module `Langlands.BaseChange.TwistedCharacterRegularValues`) at both universe tuples;
3. `RegularTransferStatement.{u, v}`: `regularTransfer` (module
   `Langlands.BaseChange.RegularTransfer`);
4. `ConcordantIntegralEqualityStatement.{u, v}`: `concordantIntegralEquality_of_integrable`
   (module `Langlands.BaseChange.SigmaLiftCharacterIdentity.Reduction`) applied to
   premise 6, which specializes the comparison of integrals from integrable concordant
   functions to Schwartz–Bruhat functions;
5. `SigmaLiftCharacterIdentity.SigmaRegularOpenStatement.{u, v}`:
   `SigmaLiftCharacterIdentity.sigmaRegularOpen_of_cyclicNormLemma` (module
   `Langlands.BaseChange.SigmaLiftCharacterIdentity.RegularOpen`) applied to
   `cyclicNormLemma` (module `Langlands.BaseChange.CyclicNormLemma`);
6. `ConcordantIntegrableIntegralEqualityStatement.{u, v}`:
   `concordantIntegrableIntegralEquality` (module
   `Langlands.BaseChange.SigmaDiscreteEllipticNonvanishingReduction`);
7. `CharacterLocalIntegrabilityStatement.{u, uV}`: `characterLocalIntegrability_of_twisted`
   (module `Langlands.BaseChange.SigmaLiftCharacterIdentity.Reduction`) applied to
   `twistedCharacterLocalIntegrability.{u, u, uV}`, the degree-one case `F/F` with the
   identity automorphism;
8. `TwistedCharacterLocalIntegrabilityStatement.{u, v, uW}`:
   `twistedCharacterLocalIntegrability` (module
   `Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof`).

The proof therefore leaves exactly one premise open, the assumed
`SigmaDiscreteRegularDescentStatement`. It uses neither `LocalCyclicBaseChangeStatement`,
`CuspidalSigmaLiftExistenceStatement`, `CuspidalSigmaLiftConductorStatement` nor a cyclic
stable descent statement such as `CyclicStableDescentStatement` or
`CyclicPrimeStableCuspidalDescentStatement`.

## Sources

- Guy Henniart and Bertrand Lemaire, *Changement de base et induction automorphe pour GLₙ en
  caractéristique non nulle*, Mém. SMF 124 (2011). II.4.6, Théorème (2) (printed p. 88, PDF
  p. 96) is the descent of σ-discrete series. II.6.16–II.6.17 (printed pp. 131–132, PDF
  pp. 139–140) prove it: a global argument gives a nonzero constant `c` and the trace
  identity at the place `v₀` on concordant pairs supported in the σ-regular and regular sets,
  and the proof ends with "Donc Π₀ est un σ-relèvement de τ'_{v₀}". That last inference, from
  the identity on regular supports to the σ-lift, is the content of this module. It uses
  the equivalence of the σ-lift with the Shintani character identity (II.2.9, printed
  pp. 69–71) as in II.6.13 (printed pp. 129–130). Source ID
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`.
- James Arthur and Laurent Clozel, *Simple Algebras, Base Change, and the Advanced Theory of
  the Trace Formula*, Annals of Mathematics Studies 120 (1989): Chapter 1, Theorem 6.2 (b)
  (printed p. 51) and §6.3 (printed pp. 54–57). Source ID `arthur-clozel-1989-base-change`.
