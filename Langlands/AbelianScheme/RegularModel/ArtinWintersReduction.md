# The Artin–Winters numerical and geometric reduction

`regularModelArtinWintersReduction` derives
`MinimalRegularModelSemistableOfPicardTorsionStatement` from eight propositions,
taken as hypotheses:

- the entry bounds `NumericalTypeEntryBoundStatement` and the rank bound
  `NumericalTypePicardGraphBoundStatement` for numerical types;
- the closed-fibre numerical type `RegularModelNumericalDataStatement`;
- the torsion exact sequence `RegularModelPicardTorsionSequenceStatement`;
- prime-to-characteristic specialization
  `RegularModelPicardTorsionSpecializationStatement`;
- the closed-fibre genus inequalities and their equality case
  `RegularModelClosedFibreGenusBoundsStatement`;
- the Picard torsion bound `CurvePicardTorsionBoundStatement` and its equality case
  `CurvePicardGeometricEqualityStatement` for proper curves.

The proof uses the actual numerical type of the given model and the
multiplicity-one component provided by the rational point. The strict lower bound
on the prime makes the reductions of the multiplicities and of the positive
off-diagonal entries nonzero.

In the exact sequence on torsion, restrict the numerical degree map to the image
of the given `2g`-dimensional vector space. Its kernel lifts injectively to the
model Picard group and then specializes injectively to the reduced closed fibre.
The image has rank at most the cycle rank of the intersection graph. Rank-nullity
therefore gives `2g ≤ ρ + t`, with `ρ` the torsion rank of the reduced closed fibre
and `t` the graph cycle rank.

Write `h` and `q` for the arithmetic and geometric genera of the reduced closed
fibre. The hypotheses give `ρ ≤ h + q`, `t + q ≤ h`, and `h ≤ g`. These inequalities
force `h = g`, `t + q = h` and `ρ = h + q`. The genus equality gives geometric
reducedness and smooth reduced components. The torsion equality gives the
multicross condition after base change to the algebraic closure. At a multicross
point the proof applies `isOrdinaryDoublePoint_of_modelClosedFibre_multicross`.
A smooth component through the point is cut out locally by one equation, so the
point has two branches. The closed-fibre comparison
`regularModelSemistable_of_quotientResidueField` then gives semistability over the valuation
ring.

## Sources

The argument follows the use of Picard rank in the Stacks Project, *Semistable
Reduction*, version `ed88ff78`, Sections 16 and 17 (tags 0CEG and 0CEI,
pp. 55–58). It uses Proposition 7.4 (tag 0C9X, pp. 32–33) and Lemmas 13.3 and
13.4 (tags 0CAD and 0CAE, pp. 49–50). Genus one and higher genus are treated
alike once the numerical entry and rank bounds are supplied. The Picard criterion
is from the Stacks Project, *Algebraic Curves*, version `ed88ff78`,
Proposition 17.3 (tag 0C20, pp. 37–38) and Lemma 18.6 (tag 0CE6, pp. 39–40).
[Section 16](https://stacks.math.columbia.edu/tag/0CEG)
[Section 17](https://stacks.math.columbia.edu/tag/0CEI)
