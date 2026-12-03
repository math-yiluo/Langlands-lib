# Trace and stable orbital integrals of the Harris packet average

`hasTrace_packetAverage` uses the Haar measure argument of
`RealRepresentation.HasTrace` on the norm-one section. Suppose \(T_i\) is
the trace-class integrated action of \(f_i\), with trace \(z_i\). The proof
adds the \(T_i\) and scales by \(m^{-1}\), using the trace-class ideal and
operator trace laws. Bochner linearity on each vector identifies this
operator with the integrated action of the pointwise average. Its trace
is \(m^{-1}\sum_i z_i\). This only uses the measure and trace witnesses, so
the lemma holds for any measure on the section.

`HarrisKottwitzPacketAverageStatement` and
`hasStableOrbitalValues_packetAverage` concern the orbital formula under
the hypothesis that each of the \(m>0\) functions has the prescribed
stable orbital values. On each left coset space for each fixed ordinary
representative, the integrand of the average is the average of the
descended integrands. This follows by evaluating at a group element
representing a coset. The finite sum is integrable and its integral is the
corresponding sum of integrals. The finite sum over signed ordinary
classes commutes with the sum over the test functions. Every summand
has the same elliptic value and the same zero value on nonelliptic
classes, so division by \(m\) gives the common value. This argument uses
the supplied quotient measures throughout and applies to all semisimple
classes.

The averaging is the step immediately after Lemma 3.1 and before Lemma 3.2
in R. Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), printed p. 659 (PDF p. 7).
[Original article](https://doi.org/10.1007/BF02100620)
