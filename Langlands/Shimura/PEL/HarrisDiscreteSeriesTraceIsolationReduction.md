# Harris trace isolation from relative trace realization and disjointness

`HarrisDiscreteSeriesTraceIsolationReductionStatement` implies
`HarrisDiscreteSeriesTraceIsolationStatement` from
`HarrisTraceIsolationSpectralInputs`. The spectral inputs require a common system
of `BasicTraceFamily` data at each inverse central character \(\chi^{-1}\) and
Haar measure \(\mu\) on \(G_1=\{g:|\nu(g)|=1\}\).

- `HarrisFixedCentralTraceRealizationStatement` takes an equivalence-invariant
  trace profile of finite support modulo equivalence on the tempered spectrum
  at \(\chi^{-1}\). If the sum of its values on the constituents of each proper
  family vanishes at every imaginary relative parameter, it realizes the
  profile on that spectrum by a smooth, compactly supported section function.
  The section function has a finite-dimensional span under left translation
  by `harrisCompactFactor D C`.
- `HarrisProperInductionDisjointnessStatement` asserts that no constituent of
  that family system at an imaginary relative parameter is equivalent to an
  essentially discrete-series representation at \(\chi^{-1}\).

The family system in the source application is the image of the actual proper
cuspidal induction data on the fixed-character slice. Clozel–Delorme's
Theorem 1′ is formulated on the tempered dual of the full real points. Its
conditions are finite \(K\)-type support and the Paley–Wiener condition along
the basic families, with traces on a reducible basic representation obtained
by summing over its irreducible constituents. The disjointness in the
Corollaire gives the vanishing of the proper-family sums for a discrete-series
profile. [Clozel–Delorme 1990, §2.1, p. 198, §5.1, pp. 211–212, and §5.2, pp. 212–213](https://www.numdam.org/articles/10.24033/asens.1602/)

To supply the relative input from Theorem 1′ requires a comparison of the
Harris spectrum and family data with the source on the full real group. The
split-centre decomposition identifies the group with the product of the
positive real scalars and \(G_1\). On the full tempered dual the relative
profile extends along unitary twists in the positive scalar coordinate using
the Fourier transform of a compactly supported smooth bump of integral one.
A \(K\)-type for each supported class gives a finite set of \(K\)-types for
that extension. The zero sums give zero transforms on the proper families and
the bump supplies the inverse transform in the split variable for the
full-group Levi. Integrating a full-group realization along the positive
scalars with the product Haar measure is the corresponding passage to a
section function. This comparison uses all of \(G_1\), including points of
negative multiplier when they exist. The two spectral propositions are
hypotheses of the implemented implication.

## Lean proof

For a section function \(s\), `exists_testFunction_of_normOne` uses
`TestFunction.ofNormOne` to construct its covariant extension. To supply the
continuity of the scalar character, the proof evaluates the central action
on a nonzero vector of a representation with central character \(\chi^{-1}\).
It takes the matrix coefficient against the same vector at the inverse
scalar and divides by the squared norm. A real linear functional on the
ambient algebra with value one at the identity supplies the normalization
used by the smooth extension.

The covariant extension is a linear map on functions. Each \(K_\infty\)
translate belongs to the image of the section's finite translation span
because it is the extension of a scalar multiple of a translate by the
normalized compact element. The test function and the pullback of \(s\)
along `normalized` agree on \(G_1\), so their `RealRepresentation.HasTrace`
relations use the same integrands and the same operators.

The reduction uses the profile with value \(c\) on the equivalence class of
the chosen representation \(P_0\) and zero elsewhere. Symmetry and
transitivity give invariance, the support is covered by the singleton
\(\{P_0\}\), and disjointness gives zero at every summand of each proper
family. The realization hypothesis prescribes traces on all tempered
representations at \(\chi^{-1}\). Square integrability implies temperance for
\(P_0\) by `RealRepresentation.isTempered_of_isDiscreteSeries`, so its
prescribed trace is \(c\) by reflexivity. The trace transfer applies directly
to these values. The proof uses the prescribed value \(c\) itself and works
for every \(c\in\mathbb C\).
