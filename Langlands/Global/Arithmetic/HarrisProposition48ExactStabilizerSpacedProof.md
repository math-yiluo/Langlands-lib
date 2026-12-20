# Harris's Proposition 4.8 with exact stabilizers and spaced weights

`Langlands.Global.Harris.proposition48ExactStabilizerSpaced` proves
[`Proposition48ExactStabilizerSpacedUniverseZeroStatement.{uF, uV}`](HarrisProposition48ExactStabilizerSpacedUniverseZeroStatement.md),
the abbreviation for
[`Proposition48ExactStabilizerSpacedStatement.{uF, 0, 0, 0, uV}`](HarrisProposition48MultiplicityStatement.md).
The hypotheses include condition (4.12) of Harris (1998), even degree of the
totally real field and weight gaps of at least two. The resulting weak
automorphic induction is cuspidal, regular algebraic and conjugate self-dual,
with a supercuspidal component at `Ps.v`. The local field universe `uF` and
the spectral presentation universe `uV` are independent.

The proof supplies the twenty inputs of
[`proposition48RestrictedCyclicReduction`](HarrisProposition48RestrictedCyclicReductionProof.md).
That reduction solves the auxiliary one-place problems by induction on the
normal-closure degree and passes from solutions with complex parameters to the
assertion for the original data.

* `proposition48ExactStabilizerAuxiliaryRankOne` gives the base case.
  `proposition48AuxiliaryParityNormalization` corrects the parity of the
  smaller problems. `proposition48AuxiliaryParityUntwist` and
  `proposition48ExactStabilizerParameterUntwist` undo the corrections for the
  solutions and their complex parameters. `proposition48MackeyStep` gives the
  prime cyclic step, with `proposition48ExactStabilizerMackeyInheritance` and
  `proposition48ExactStabilizerParityInheritance` accounting for the stabilizer
  and parity conditions.
* `proposition48RestrictedCyclicDistinctness` uses the smaller solutions and
  `restrictedTowerBaseChangeHeckeComponent` to distinguish local components
  in the case of a prime number of Mackey classes. The two cases use
  `proposition48RestrictedCyclicPrimeBranch` and
  `proposition48RestrictedCyclicSingletonBranch`.
* Both branches use Harris's Theorem 1.2 with multiplicity.
  [`harrisEvenGeometricMultiplicityUniverseZero`](../../Shimura/PEL/RightFrame/HarrisEvenGeometricMultiplicityUniverseZeroProof.md)
  supplies the geometric representation for a CM field in `Type`. We take
  both the representation and the local factors in universe `uV`.
  [`harris1998Multiplicity_of_evenGeometric`](../../Galois/HarrisEvenGeometricMultiplicityStatement.md)
  twists the geometric representation in rank \(a n\) by the \((n-1)\)-st
  power of the cyclotomic character. `galoisSemisimplification` preserves the
  rank and the Euler polynomials in the resulting normalization. Both branches
  also use `cuspidalSpectralRigidity`, `proposition48IsobaricInvariance`,
  `restrictedCyclicWeakBaseChangeComplexPlace` and `cuspidalComplexParameterBridgeTC`.
* In the prime branch, `restrictedCyclicRegularInduction_of_nonsplitPlaces`
  applies `cyclicRegularInductionAtNonsplitPlaces` to a place and its distinct
  complex conjugate. `cyclicWeakInductionSupercuspidal` supplies the
  supercuspidality result for weak induction.
* In the singleton branch, `restrictedCyclicStableDescentReduction` uses
  `twistedSupercuspidalCuspFormMatching` for the local matching of cusp
  forms. `restrictedCyclicWeakBaseChangeSupercuspidal_by_pairOrders` supplies
  the supercuspidality result for descent.
