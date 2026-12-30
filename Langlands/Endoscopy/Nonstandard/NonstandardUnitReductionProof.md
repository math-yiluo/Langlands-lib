# From Ngô's theorem and facet independence to nonstandard unit transfer

The module `Langlands.Endoscopy.Nonstandard.NonstandardUnitReductionProof` proves
`Langlands.Endoscopy.Nonstandard.NonstandardUnitReductionStatement` (module
[UnitTransferReduction](UnitTransferReduction.md)) as the theorem
`Langlands.Endoscopy.Nonstandard.nonstandardUnitReduction`. Its corollary
`Langlands.Endoscopy.Nonstandard.nonstandardUnitApplication` proves
`Langlands.Endoscopy.Nonstandard.NonstandardUnitApplicationStatement` from
[UnitApplication](UnitApplication.md).

## Statement

`NonstandardUnitReductionStatement` asserts that Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Théorème 1.12.7 (`Langlands.Ngo.NonstandardStatement`, in
universe zero) and the single-orbit comparison at the hyperspecial facet
(`Weighted.WeightedFacetIndependenceStatement`, in universe zero) give
`NonstandardUnitSumsStatement`. For every rank bound $n$ there is a bound $N$
such that, over every nonarchimedean local field $F$ of characteristic zero with
residue characteristic $p > N$, for every nonstandard triple `T` of ranks at most
$n$ with positive $p$-unit scales, every pair of reductive integral models with
ambient Haar measures of mass one on their integral points and the indicators of
the two hyperspecial Lie lattices, the stable sums match
(`T.toLeviTriple.SumsMatch dg dh f h`).

Under the same two premises the corollary gives `NonstandardUnitStatement`,
with `T.toLeviTriple.Matches dg dh f h` for the same data. This is the
unit identity of J.-L. Waldspurger, *L'endoscopie tordue n'est pas si tordue*,
§4.10. It applies to the triple in §4.11(f) (p. 52) once the triple and the
required hyperspecial data and bounds are given.

## Inputs

The three theorems used below lie in the namespace
`Langlands.Endoscopy.Nonstandard.PrescribedDiagrams`.

- `AllMeasures.fullLeviTransfer` (module
  [FullLeviTransferAllMeasuresProof](FullLeviTransferAllMeasuresProof.md)) proves
  `AllMeasures.FullLeviTransferStatement`. Under the rank and characteristic
  hypotheses below, facet independence and the Laurent input over $k((t))$
  give `FullLeviIdentity M U W` over $F$ when $k$ and the residue field of $F$
  have the same cardinality.
- `AllMeasures.ngoFullLevi` (module [NgoFullLeviAllMeasuresProof](NgoFullLeviAllMeasuresProof.md)) proves
  `AllMeasures.NgoFullLeviStatement`. Ngô's theorem gives the Laurent input
  `AllMeasures.LaurentPairedInput M k` at the full Levi pair for every finite field
  $k$ that is good for the isogeny (`GoodResidueCharacteristic`). For each
  admissible choice of quotient, frame, diagrams and characteristic, this input
  gives families with the prescribed diagrams. Their paired identity holds for
  every choice of the two measure systems.
- `unitRealization` (module [UnitRealizationProof](UnitRealizationProof.md)) proves
  `UnitRealizationStatement`, the realization in characteristic zero.

## Proof of the stable sum identity

Assume Ngô's theorem and `WeightedFacetIndependenceStatement`, and fix the rank
bound $n$.

1. Take the bound $N$ given by `unitRealization` for $n$. This choice precedes
   the choice of the field and the triple.
2. Fix $F$, its algebraic closure $K$, the triple `T` and the remaining data of
   `NonstandardUnitSumsStatement`, and let $p$ be the residue characteristic of
   $F$. The realization gives $2 < p$, `WaldspurgerGood n p`,
   `T.j.LatticeCompatible p` and `GoodResidueCharacteristic T.j` for the residue
   field of $F$. It also gives a finite group $\Gamma$ of order prime to $p$, a common action
   $\rho$ of $\Gamma$ on `T.j`, the full Levi pair $M$ of $\rho$, an unramified
   quotient $\pi$ of $F$ onto $\Gamma$, a real frame $e$ invariant under
   `ρ.first`, and two unramified stable Lie families $U, W$ over $F$, such that
   `FullLeviIdentity M U W` implies `T.toLeviTriple.SumsMatch dg dh f h`.
3. Take $k$ to be the finite field `LocalField.ResidueField F`. Apply
   `AllMeasures.ngoFullLevi` to Ngô's theorem, the full Levi pair $M$ and $k$,
   using the goodness of $k$ for `T.j` from step 2. This gives
   `AllMeasures.LaurentPairedInput M k`.
4. Apply `AllMeasures.fullLeviTransfer` with $n$, $M$, $k$ and $\pi$.
   The equality `LocalField.residueCardinality F = Nat.card k` holds by
   definition, so `rfl` proves it. Since $p$ is `ringChar k`, the original rank
   bounds and the characteristic and group order conditions from step 2 apply
   directly. Supply facet independence and the Laurent input from step 3. The
   comparison gives `FullLeviIdentity M U W` for the unramified families $U,W$
   and invariant frame of step 2.
5. The implication from the realization turns this identity into
   `T.toLeviTriple.SumsMatch dg dh f h`.

## From stable sums to matching

The corollary applies [nonstandardUnitAssembly](NonstandardUnitAssemblyProof.md)
to this stable sum theorem. For each $n$ the assembly keeps its witness $N$.
The two other inputs to the assembly hold in characteristic zero without a
further lower bound on the residue characteristic.

Fix a regular toral point $X$ for which the stable classes of $X$ and
$X' = T.\mathrm{toLeviTriple}.\mathrm{lieMap}(X)$ both have rational points.
The definition of [LeviTriple.Matches](TripleTransfer.md) requires two things.

1. **Existence.** [tripleFamiliesReduction](TripleFamiliesReductionProof.md)
   supplies stable families $D,E$ with `MatchedMeasures`. It uses
   [LieKernel.toralReps](../LieKernel/ToralRepsProof.md) for finite systems of
   rational orbit representatives and [identifiedCentralizers](IdentifiedCentralizersProof.md)
   for the linear identifications of their centralizer Lie algebras. The orbit
   measures can be chosen with a prescribed additive Haar measure on each such
   Lie algebra. This follows from [orbitMeasuresReduction](OrbitMeasuresReductionProof.md)
   applied to `LieKernel.toralReps`,
   [LieKernel.cartanExponentialExists](../LieKernel/CartanExponentialProof.md)
   and [reductiveDescent](ReductiveDescentProof.md). Thus the families can be
   chosen so that for each pair of representatives the identification pushes
   the first centralizer Lie measure forward to the second.
2. **Convergence and equality for every matched pair.** For arbitrary matched
   $D,E$, [stableFamilyConverges](TripleConvergesProof.md) gives `D.Converges f`
   at $X$ and `E.Converges h` at $X'$. The second application uses
   `LeviTriple.toralRegular_lieMap_iff` to transport regularity. These clauses
   assert integrability of each orbit function against its quotient measure.
   Applying `SumsMatch` to these very families gives `D.sum f = E.sum h`.
