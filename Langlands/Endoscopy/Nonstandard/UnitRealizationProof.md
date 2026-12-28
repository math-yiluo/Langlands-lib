# The characteristic-zero realization at the full Levi pair

This module proves `Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.UnitRealizationStatement`
(stated in `Langlands.Endoscopy.Nonstandard.UnitTransferReductionByDiagram`) as the theorem
`Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.unitRealization`.

## Statement

Fix a rank bound `n`. The theorem gives a bound `N` depending only on `n`.
Let `F` be a nonarchimedean local field of characteristic zero with residue
characteristic `p > N`. Consider a nonstandard triple of ranks at most `n`
with positive `p`-unit scales and reductive integral models on both sides.
Take ambient Haar measures giving the integral points mass one and Lie test
functions equal to the indicators of the corresponding hyperspecial lattices.

Then `p > 2`, the Waldspurger and Ngô conditions on `p` hold, and the lattices
are compatible at `p`. The theorem supplies a common unramified action of a
finite group of order prime to `p` on the two based root data, the full Levi
pair and two unramified stable Lie families with compatible frames. For
these families `FullLeviIdentity` implies `SumsMatch` for the two indicators.
This implication is the realization step in the comparison of regular classes
and hyperspecial indicators in Waldspurger, *L'endoscopie tordue n'est pas si
tordue*, §§1.7 and 4.10.

## Proof

The Library splits the statement into four steps, stated in
`Langlands.Endoscopy.Nonstandard.UnitRealizationSteps`, and proves in
`Langlands.Endoscopy.Nonstandard.UnitRealizationStepsProof` that they imply it
(`Realization.unitRealizationReduction`, which takes the maximum of the four bounds).
The proof applies that reduction to the following results.

- `Realization.realizationBounds` in `RealizationBoundsProof` uses
  `Weighted.eventualBound n` to obtain the numerical conditions on `p`
  and lattice compatibility.
- `Realization.unramifiedAction` in `UnramifiedActionProof` uses the models
  to obtain the common action, the full Levi pair, the invariant frame on
  the first side and the correspondence of regular parameters. Its bound
  is `n!`.
- `Realization.hyperspecialFamily` in `HyperspecialFamilyProof` applies to
  each group separately. It builds a family from the given model and Lie
  lattice with bound zero. The second application uses the first frame
  transported by `realPush T.j`.
- For the normalization at corresponding regular points, `Realization.centralizerIsogeny`
  in `CentralizerIsogenyProof` gives continuous homomorphisms between the two
  stabilizers in both directions. Both composites raise elements to the same
  power prime to `p`. Near zero the forward map respects Lie exponentials
  after multiplying the centralizer identification by an integer prime to
  `p`. From this comparison, `Realization.matchedMassReduction` in
  `CentralizerMassProof` deduces equality of the masses of the positive
  parts of the stabilizers for matched measures. Finally,
  `Realization.matchedPositiveReduction` in `UnitRealizationMassesProof`
  adds the equality of discriminant factors, positivity of the factors
  and positivity and finiteness of the common mass.

The reduction uses `pairedLocalMeasures` to equip the two families with
compatible measures. At corresponding parameters `FullLeviIdentity`
equates the two `stable` values. By `PairedAt.positiveStable`, multiplying
both values by the same positive scalar gives their respective
`positiveStable` values. The two applications of `hyperspecialFamily`
identify these with `positiveSum` for the stable families in `SumsMatch`.

Each summand in `positiveSum` is an orbital integral multiplied by a
discriminant factor and the mass of the positive part of its stabilizer.
For the matched measures in `SumsMatch`, the fourth step compares these
factors for every pair of representatives on opposite sides. Each stable
class is nonempty, so we can fix one representative on each side and
compare it with all representatives on the other. Thus the product of
the factors is constant across both sums. Its positivity and finiteness
allow `sum_eq_of_positiveSum_eq` to cancel it, giving the equality of
stable sums required by `SumsMatch`.
