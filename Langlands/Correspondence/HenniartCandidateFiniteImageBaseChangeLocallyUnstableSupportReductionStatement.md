# Finite-image compatibility from seven global inputs, with unitary support comparison

The module
`Langlands.Correspondence.HenniartCandidateFiniteImageBaseChangeLocallyUnstableSupportReductionStatement`
defines one proposition,
`Langlands.Henniart.CandidateFiniteImageBaseChangeLocallyUnstableSupportReductionStatement.{uK, uW, uV, uP}`.
It is the implication from seven named global inputs to
`Langlands.Henniart.CandidateFiniteImageBaseChangeCompatibilityReductionStatement.{uK, uW, uV}`
(module `Langlands.Correspondence.HenniartCandidateBaseChangeFiniteImageReductionStatement`).
The module contains the definition only.

## The conclusion

`CandidateFiniteImageBaseChangeCompatibilityReductionStatement` assumes
`CandidateExistenceStatement`. It asserts `IsCandidateBaseChangeCompatibleOnFiniteImage S Ch`
for every cyclic step `S` of prime degree of p-adic fields and every weak cyclic base
change `Ch` of `S` that σ-lifts certify on supercuspidal classes for every `σ ≠ 1`.
For an irreducible Weil class of `S.base` that factors through a finite quotient of the
absolute Galois group, the predicate says that `Ch` sends Henniart's extension of its
stable image to the multiset of the extended stable images of its restriction
constituents over `S.top` (Henniart (2000), §4.4). The page of
[`CandidateFiniteImageBaseChangeSpacedReductionStatement`](HenniartCandidateFiniteImageBaseChangeSpacedReductionStatement.md)
states the predicate in full.

## The inputs

In this order:

1. `Langlands.Global.Harris.Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, uP}`
   (module `Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement`):
   Harris (1998), Proposition 4.8, for exact-stabilizer data with even real degree of
   the base field and weights at distance at least two.
2. `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.AssociatedSupercuspidalInductionTCStatement.{0, uW, uP, uP}`
   (module `Langlands.Automorphic.AssociatedFactorTCStatement`):
   Henniart (2000), Théorème 2.4, totally complex base.
3. `Langlands.Global.PoleComparison.RelativeCertifiedPoleComparisonsTCStatement.{0, uW, uP}`
   (module `Langlands.Global.Factors.PoleComparisonTCStatement`):
   Henniart (2000), Corollaire 2.4 and Lemme 2.8, totally complex base.
4. `Langlands.Global.PoleComparison.HenniartCompositeMapTCStatement.{0, uK, uW, uP, uW}`
   (module `Langlands.Global.Factors.PoleComparisonTCStatement`):
   Henniart (2000), 3.8, totally complex base.
5. `Langlands.BaseChange.SigmaLiftUniquenessStatement.{uK, uK, uV, max uK uV, max uK uV}`
   (module `Langlands.BaseChange.SigmaLiftUniquenessStatement`):
   Henniart–Lemaire (2011), II.2.9, Remarque (2).
6. `Langlands.Automorphic.IsobaricData.CyclicBaseChangeUnitarySupportComparisonStatement.{uK, uV, 0, 0, uP, uP}`
   (module `Langlands.Automorphic.Unramified.CyclicBaseChangeUnitarySupportComparisonStatement`).
   Let `S` be a cyclic step of prime degree of p-adic fields with a weak cyclic base
   change `Ch` (`IsWeakCyclicBaseChange S Ch`) certified by σ-lifts for every `σ ≠ 1`,
   and let `E/F` be a cyclic extension of number fields of the same degree, unramified at
   the infinite places (`IsUnramifiedAtInfinitePlaces F E`). Let `DE` over `E` and `DF` over `F` be unitary
   isobaric data with `DE` a weak base change of `DF`, let `v` be a finite place of `F`
   with a unique place `w` of `E` above it, and identify the completions at `v` and `w`
   with the two ends of `S` compatibly with the embedding. For attached local
   supercuspidal supports `sF` of `DF` at `v` and `sE` of `DE` at `w` that are both
   unitary (`IsobaricData.IsUnitarySupport`: the lattice element of the support lies in
   the image of `PadicSupercuspidal.includeUnitary`), the lattice map
   `cyclicBaseChangeLatticeMap S Ch` sends the lattice element of `sF` to that of `sE`.
   This is the nonsplit clause of the support form of the strong lifting theorem of
   Arthur–Clozel (1989), Chapter III, Theorem 5.1, as a statement in its own right for
   unitary supports.
7. `Langlands.Global.HenniartMonomialCyclicTransferExactStabilizerLocallyUnstableStatement.{uK, uW, uP}`
   (module
   `Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferExactStabilizerLocallyUnstableStatement`):
   the monomial cyclic transfer for a relatively regular conjugate-inverse Hecke
   character of a CM field with a spaced exact-stabilizer datum, under the alternative at
   the auxiliary place: either the cyclic extension embeds in the inducing field inside
   the Galois field, or no supercuspidal component at the auxiliary place of a
   presentation of the cuspidal class is isomorphic to its twist by the local component
   of a norm-kernel character composed with the determinant.

The number fields of inputs 1–4, 6 and 7 are in universe `0`.

## Comparison with the strong support statement

The other reductions of the same conclusion,
`Langlands.Henniart.CandidateFiniteImageBaseChangeSpacedReductionStatement` (module
`Langlands.Correspondence.HenniartCandidateFiniteImageBaseChangeSpacedReductionStatement`)
and `Langlands.Henniart.CandidateFiniteImageBaseChangeLocallyUnstableReductionStatement`
(module `Langlands.Correspondence.HenniartCandidateFiniteImageBaseChangeLocallyUnstableReduction`),
take as sixth input
`Langlands.Automorphic.Unramified.CyclicStrongBaseChangeSupportStatement.{uK, uV, 0, 0, uP, uP}`.
That statement has four clauses, for nonsplit finite places (N′), split finite places, and
places above complex and above real places. Its clause N′ says that the base change by
`Ch` of any attached support of `DF` at `v` is an attached support of `DE` at `w`. The
input 6 here concerns the same nonsplit situation, in lattice form, and adds three
hypotheses: the local map is a weak cyclic base change, the extension is unramified at
the infinite places, and both supports are unitary. Inputs 1–5 and 7 and the
conclusion here are those of `CandidateFiniteImageBaseChangeLocallyUnstableReductionStatement`,
at the same universe levels. This module does not state an implication between the
sixth inputs.

## Origin

The implication is not a statement of the literature. It is the relative version of the
construction of candidates in Henniart (2000), §§3.3–3.8 and 4.1, followed by the local
evaluation of stable images (§§4.1–4.4).

## Universes

`uK` is the universe of the local fields, `uW` that of the Weil representation carriers,
`uV` that of the local automorphic carriers, and `uP` that of the global presentations.
They are independent, and `uP` does not occur in the conclusion.

## Sources

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
  Trace Formula*, Annals of Mathematics Studies 120 (1989): Chapter III, Theorem 5.1,
  printed pp. 212–213. Registered `arthur-clozel-1989-base-change`.
- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field, n < p*,
  Invent. Math. 134 (1998), 177–210: Proposition 4.8, printed p. 201. Registered
  `harris-1998-local-langlands`.
- G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur un corps
  p-adique*, Invent. Math. 139 (2000), 439–455: Théorème 2.4, printed p. 445; Lemme 2.8,
  printed pp. 447–448; §§3.3–3.8, printed pp. 449–451; §§4.1–4.4, printed pp. 452–453.
  Registered `henniart-2000-simple-proof`.
- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour GL_n en
  caractéristique non nulle*, Mém. SMF 124 (2011): II.2.9, Remarque (2), printed
  pp. 69–70.
