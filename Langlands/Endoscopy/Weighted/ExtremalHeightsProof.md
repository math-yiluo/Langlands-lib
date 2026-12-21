# Modified heights and the generic limit from extremal vectors: proofs

The module `Langlands.Endoscopy.Weighted.ExtremalHeightsProof` proves
[`ExtremalHeightsStatement`](ExtremalHeights.md) as
`Unramified.extremalHeights`. It is the conjunction of three clauses:

* `SymmetricPowerStatement` is `Unramified.symmetricPower`, and
* `ExtremalCoordinatesStatement` is `Unramified.extremalCoordinates`, both from
  [`ExtremalCoordinatesProof`](ExtremalCoordinatesProof.md);
* `ExtremalLimitStatement` is `Unramified.extremalLimit`, proved here.

The argument for the limit is the one on the page of the statement. It
follows Arthur, *The local behaviour of weighted orbital integrals*,
Corollary 4.3, p. 244, and Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.5, pp. 194–196.

## The limit

`extremalLimit_of` derives `ExtremalLimitStatement` from
`ExtremalCoordinatesStatement` and
[`ChartReductionStatement`](OrbitIntegrability.md). Let the data be as in the
statement, with constants separated by `S`. Then:

1. `dense_positions` (from `UnitSpecializationProof`) turns the separation of
   constants into density of `positions F S`.
2. The coordinate statement then gives a polynomial list `B` for which
   `(A.relist B).HasCoordinates` holds.
3. `ChartReductionStatement`, applied to the chart `C.relist B` and the Levi
   data `A.relist B`, gives two things. First, `IntegrableAt` holds eventually
   for every intermediate weight. Second, some `g` in the span of
   `radicalTerms F I S D` agrees generically with the deformation. `relist`
   keeps the chart's measures, test, chart map and Levi data, and changes only
   the list of polynomials. So the integrability is the integrability for
   `C` and `A.weight L`, and the deformation is `A.deformation`, both by
   definition.
4. `radicalLimit : RadicalLimitStatement` (from `RadicalTermsProof`), applied
   to `A.deformation` and `g`, gives the `CompactValue` at the generic limit
   and the convergence to it.

`extremalLimit` instantiates `extremalLimit_of` with `extremalCoordinates`
and `chartReduction : ChartReductionStatement` from `OrbitIntegrabilityProof`.
`extremalHeights` collects the three clauses.
