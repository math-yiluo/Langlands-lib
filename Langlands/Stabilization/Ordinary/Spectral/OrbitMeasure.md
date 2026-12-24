# Comparing measures on induced spectral labels

Arthur, *A stable trace formula I*, §7, pp. 97–98, gives the measure on
both the endoscopic representation labels and the stable labels by summing
pushforwards on relative twist spaces. In the proof of Theorem 10.6,
p. 144, both measures occur in the same inversion argument.

`OrbitMeasure` works at one Levi $N$. It uses the relative twists, Haar
measures and Weyl ratios of `LeviInputs.Level.InducingFamilies`, with a
separate countable set of inducing labels at each $M\le N$ and an almost
everywhere measurable map for each label. This allows a label space larger
than the unitary classes. `measure_ordinary` identifies the ordinary
specialization with `InducingFamilies.spectralMeasure` by definition. For
other labels one needs the corresponding maps and identification of their
twist measures in these coordinates.

`Pairing` gives an analytic criterion for comparing two integrands. For
each inducing Levi suppose both have expansions along these maps, one by
rows and one by columns of an array of functions of the twist. Assume
strong measurability of both integrands, integrability of the entries, and
summability of the integrated norms over all pairs of discrete labels.
Then both integrands are integrable and their integrals coincide.

The proof bounds the norm integral of a row sum by the sum of the norm
integrals via the nonnegative integral. This is the estimate used in
`TraceFormula.Ordinary.OrbitIntegral` for grouping by local label. Summing
it gives integrability for the sum of pushforward measures. Integrating
each row termwise gives a single sum over pairs. Transposing the array
and exchanging the pair coordinates gives the same value for the other
integrand. The Weyl ratios agree term by term in the finite sum over Levis.

The criterion assumes the absolute estimate on the array. It does not
assert spectral inversion, construct transfer factors, or identify any
particular endoscopic family with the required maps.
