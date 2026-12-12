# Complex flat sections for the Gauss sum comparison

The comparison in Kazhdan and Patterson, *Metaplectic forms*, §II.3, p. 134,
uses a product of complex Jacquet integrals. A flat section at each complex
place can be chosen so that its integral is entire in the inducing shift
and has nonzero value at zero shift. `gaussAdelicComplexPhase` restricts the
adelic additive character to the completion, expresses it in the complex
coordinate, and evaluates it on \(-az\) for the scaling unit \(a\).

`exists_gaussComplexFlatFamily` takes a continuous character of the adelic
power center and its restriction along the split complex diagonal. The polar
parameter calculation of `kpComplexPlaceFlatRestriction` supplies the
weights \(k\) and starting exponents \(e\). The scaled Jacquet phase is
continuous and equals one at the origin.

The open-cell construction in `exists_kpRankTwoGaussComplexJacquetIntegral_ne_zero`
then gives a smooth flat family \(F\) in the complex principal series with
nonzero Jacquet value at \(e\). Each \(F(s)\) is nonzero. Composing the entire
Jacquet integral of \(F\) with \(\nu\mapsto e+\nu\) gives the desired
dependence on the inducing shift.
