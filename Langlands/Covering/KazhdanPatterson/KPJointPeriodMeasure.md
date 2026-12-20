# Measures for projected kernel periods

`kpProjectedPeriod` integrates `kpProjectedDiagonal` over a subset of
$\Delta\backslash H$ with the supplied quotient measure.

Suppose $p:G\to H$ is proper, carries the ambient measure to the chosen
measure on $H$ and identifies $\Gamma$ bijectively with the closed discrete
subgroup $\Delta$. Assume $H$ is locally compact and second countable.
For compatible quotient measures with counting measures on the subgroups,
`kpPeriodProjection.measurePreserving` proves equality of the pushed and
target measures. The subgroup map preserves counting measure by bijectivity.
Properness on the quotients from `kpPeriodProjection.proper` implies that
the pushforward is finite on compact sets, hence regular in the target
setting. Apply `kpTrace_quotient_integral` on compactly supported continuous
real functions and use regular measure extensionality.

For an open quotient homomorphism with central kernel, a discrete subgroup
$\Gamma$ of a locally compact Hausdorff group $G$, and a compactly supported
continuous complex test, `kpProjectedPeriod.eq_preimage` takes the measure
preserving property as input. It applies the set integral change of
variables to the continuous descended diagonal, then evaluates it on every
lift by `kpProjectedDiagonal.apply`. Thus the projected period on any
measurable set equals the covering diagonal integral on its full preimage.
This is an identity of Bochner integrals and makes no integrability claim
for unbounded regions.
