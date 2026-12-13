# Regular chart norm fibres

`chartNormFibreComparison` proves `ChartNormFibreComparison D c` for each
multiplier constraint on a finite nonempty product of unramified unitary
similitude data of nonzero rank.

The proof applies `SimilitudeChartDatum.chartNormFibreComparison_of_classDescription`
to `unramifiedSimilitudeRegularClassDescription (D.relative i)` at each factor.
The relative descriptions provide finite systems of ordinary and twisted
conjugacy representatives. The chart comparison refines these using the
multiplier quotients. It also supplies the scalar norm and Hilbert 90
identities, the adjustment to a prescribed multiplier, and the centralizer
intersection identities.

The multiplier comparison uses the products of similitude groups in
R. E. Kottwitz, *Base change for unit elements of Hecke algebras*, Compositio
Math. 60 (1986), §4, pp. 249–250, and L. Clozel, *The fundamental lemma for
stable base change*, Duke Math. J. 61 (1990), §6.1(b)–(c), pp. 282–285.
The relative regular-class input follows J.-P. Labesse, *Cohomologie,
stabilisation et changement de base*, Astérisque 257 (1999), §2.5,
pp. 61–62.
