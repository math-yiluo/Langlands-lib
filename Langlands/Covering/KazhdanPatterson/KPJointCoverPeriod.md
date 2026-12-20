# The covering period on the norm-one quotient

For `C : KPTraceCoverData hζ (r+1) c`, let $M$ be the cover modulo
the lifted positive split centre and $N$ the determinant-norm-one
linear group. Write $\Gamma,\Delta$ for the respective rational subgroups.
`C.periodProjection` is the map $\Gamma\backslash M\to\Delta\backslash N$
induced by `kpSplitCentreQuotientProjection`. The rational projection
formula on the lift gives `periodProjection_map` and
`kpTraceProjection_injOn` gives injectivity on the rational subgroup.
To prove `periodProjection_central`, lift a kernel element $z$ using the
split coordinates $(1,z)$ of `kpTraceCoverSplit`. Its projection before
taking the quotient has determinant norm one and therefore equals the
identity by `kpSplitCentreQuotientProjection_val_of_normOne`. This lift
commutes with every element by `kpNumberFieldAdelicProjection_ker_commute`,
which gives centrality in $M$ after passing to the quotient.

`periodProjection_proper` follows from properness of the ambient projection
when $N$ is locally compact. With $N$ also second countable, take a measure
on $M$ satisfying `ProjectionMeasure` for the transported norm-one Haar
measure and a compatible quotient measure for counting measure on $\Gamma$.
`periodProjection_preserving` then follows from
`kpPeriodProjection.measurePreserving` and `ordinaryPeriodMeasure_compatible`.
In particular `C.coveringPeriod`, defined by integrating on the ordinary
quotient with `ordinaryPeriodMeasure`, equals the covering diagonal integral
on the preimage of the measurable cutoff for every compactly supported
continuous complex test. This last assertion applies
`kpProjectedPeriod.eq_preimage` with the open quotient property of the
ambient projection.
