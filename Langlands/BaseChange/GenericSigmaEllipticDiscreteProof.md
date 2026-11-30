# Generic σ-elliptic representations are σ-discrete series

The module `Langlands.BaseChange.GenericSigmaEllipticDiscreteProof` proves
`Langlands.BaseChange.GenericSigmaEllipticDiscreteStatement` (module
`Langlands.BaseChange.GenericSigmaEllipticDiscreteStatement`) as the theorem
`Langlands.BaseChange.genericSigmaEllipticDiscrete`, at its three universe parameters `u`, `v`
and `uW`, with no added hypothesis.

## Statement

Let `F` be a nonarchimedean local field of characteristic zero and `E` a field that is a cyclic
`F`-algebra of group `⟨σ⟩` of order `l` (`IsCyclicAlgebra σ l`) with its module topology, and let
`r : ℕ`. Let `τ` be an admissible representation of `GL_{r+1}(E)` on a complex vector space `W`
that is generic for some unitary additive character `ψ` of `E` (`Whittaker.IsGeneric`, which
includes irreducibility), with a central character `χ` of absolute value `1`. Let `A` be an
isomorphism of `τ` onto `τ^σ` (`SigmaIntertwiner`) and `μ` a Haar measure on `GL_{r+1}(E)`. If
some Schwartz–Bruhat function `φ` whose σ-orbital integrals vanish at every σ-regular element
that is not σ-elliptic (`SigmaOrbitalIntegralsVanishOffElliptic`) has
`tr(τ(φ) ∘ A) ≠ 0` (`twistedDistribution`), then `τ` is a σ-discrete series representation
(`IsSigmaDiscreteSeries`). This is Henniart–Lemaire 2011, II.5.8, Lemme, as used in II.5.15,
Proposition 1, and Arthur–Clozel 1989, Chapter 1, Lemma 2.11.

## Proof

The proof is one application of two theorems of the Library, with explicit universe
parameters `u, v, uW` in both:

- `genericSigmaEllipticDiscrete_of_twistedCharacterLocalIntegrability` (module
  `Langlands.BaseChange.GenericSigmaEllipticDiscreteFromLocalIntegrability`) proves
  `TwistedCharacterLocalIntegrabilityStatement.{u, v, uW} →
  GenericSigmaEllipticDiscreteStatement.{u, v, uW}`. It applies
  `genericSigmaEllipticDiscreteReduction` (module
  `Langlands.BaseChange.GenericSigmaEllipticDiscreteReduction`) to its hypothesis and to the
  theorems `sigmaInducedEllipticVanishing` (a σ-stable representation induced from a proper
  standard block parabolic has twisted trace zero on test functions supported in the σ-elliptic
  set) and `genericSigmaNoninducedTempered` (a generic σ-stable representation with unitary
  central character that is not such an induction is tempered).
- `twistedCharacterLocalIntegrability` (module
  `Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof`) proves
  `TwistedCharacterLocalIntegrabilityStatement.{u, v, uW}`: for a cyclic `F`-algebra `E`, the
  twisted character `φ ↦ tr(τ(φ) ∘ A)` of an irreducible admissible representation `τ` of
  `GL_n(E)` with an isomorphism `A` of `τ` onto `τ^σ` is given by a function that is locally
  integrable for every Haar measure and locally constant near every σ-regular element
  (Clozel 1987, Theorem 1; Arthur–Clozel 1989, Chapter 1, Proposition 2.2).

The term `genericSigmaEllipticDiscrete_of_twistedCharacterLocalIntegrability
twistedCharacterLocalIntegrability` has type `GenericSigmaEllipticDiscreteStatement.{u, v, uW}`.

The mathematical argument, given in full in the Markdown of
`Langlands.BaseChange.GenericSigmaEllipticDiscreteReduction`, runs as follows. Local
integrability gives the twisted character function `Θ` of `(τ, A)`, invariant under
σ-conjugation at σ-regular elements. If `τ` were isomorphic to a σ-stable induction from a
proper standard block parabolic, the induced-trace theorem would make its twisted trace vanish
on test functions supported in the σ-elliptic set, so `Θ` would vanish on the σ-elliptic set.
Then `φ Θ` would have σ-orbital integral zero at every σ-regular element, and the comparison of
integrals of functions with the same σ-orbital integrals would give
`tr(τ(φ) ∘ A) = ∫ φ Θ dμ = 0`, against the hypothesis. So `τ` is no such induction, and the
temperedness theorem makes it tempered. With admissibility, irreducibility and σ-stability
(given by `A`), this is `IsSigmaDiscreteSeries σ (r + 1) τ`.

## Dependencies

The theorem has no hypotheses, so the proof uses no proposition of the Library as an
assumption; it uses only the theorems named above and the results their proofs use. No module
in the import closure of `Langlands.BaseChange.GenericSigmaEllipticDiscreteProof` contains any
of the names `SigmaDiscreteTwistedGlobalizationStatement`, `SigmaDiscreteDescentStatement`,
`SigmaDiscreteRegularDescentStatement`, `CuspidalSigmaLiftExistenceStatement`,
`CuspidalSigmaLiftConductorStatement`, `LocalCyclicBaseChangeStatement`,
`CyclicStableDescentStatement` or `CyclicPrimeStableCuspidalDescentStatement`, nor a name
containing `DiscreteSeriesSigmaLift` or `LocalLanglands`. The closure contains six modules of
`Langlands.Correspondence` (`AutomorphicRelations`, `Domains`, `LocalConventions`,
`OperationCompatibility`, `SupercuspidalRelations`, `UnramifiedNormalization`), imported by
`Langlands.Representation.Unramified.PrincipalSeries`; they define the domains, conventions and
compatibility conditions for a candidate local Langlands correspondence and do not state that
one exists.

## Sources

- G. Henniart, B. Lemaire, *Changement de base et induction automorphe pour GL_n en
  caractéristique non nulle*, Mém. SMF 124 (2011): II.5.8, Lemme and its proof (printed
  p. 106), and II.5.15, Proposition 1 (printed p. 117).
- J. Arthur, L. Clozel, *Simple algebras, base change, and the advanced theory of the trace
  formula*, Ann. of Math. Stud. 120 (1989): Chapter 1, Lemma 2.11 and its proof (printed
  pp. 18–19), and Proposition 2.2.
- L. Clozel, *Characters of non-connected, reductive p-adic groups*, Canad. J. Math. 39 (1987),
  149–167, Theorem 1.
