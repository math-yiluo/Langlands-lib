# Square integrability uniform in the input family and truncation parameter

`Langlands.Global.ArthurTruncation.exists_normOneTruncationFamilyUniformL2BoundOn`
fixes compact Iwasawa data, an archimedean norm-one Lie atlas, a closed
matrix realization of positive size, and a Haar measure on \(G(\mathbb A)^1\).
The inputs are a family of smooth norm-one functions invariant under left
rational translations and under a common open compact finite level on the right.
A common exponent and a constant for each differential word bound the
derivatives of all members against the matrix height.

The theorem gives a threshold for the simple-root evaluations of the
truncation parameter. For every set of parameters beyond this threshold
with bounded absolute simple-root evaluations, it gives `MemLp` with
exponent \(2\) on \(G(F)\backslash G(\mathbb A)^1\) and one bound on the
integrals of the squared norms. The bound applies to all family members
and all truncation parameters in the set, with the quotient of the
supplied Haar measure.

## Proof

The threshold is the maximum of those in `exists_isNormOneFamilyEstimate_on`
and `truncationSelfAdjoint`. The first supplies a common differentiation
order, collection of differential words and constant on the Siegel set
given by `iwasawaSiegelCovering`. Use decay exponent \(1\) and growth
exponent \(n_0=\lceil p\rceil_+ +1\), where \(p\) is the common exponent
in the derivative bounds. Specializing to a one-point measure applies
the estimate to one member at a time while retaining its constants.
The height \(H\) is bounded below by a positive constant, so
\(H^{p-n_0}\) is bounded above. The resulting bound on the weighted
derivative sum, divided by the lower bound for the height, bounds the
truncations on the Siegel set.

The preservation clause of `truncationSelfAdjoint` gives measurability
and left rational invariance on the norm-one group through
`normOneTruncation_locallyBounded`. The Siegel covering and invariance
extend the common bound to all norm-one points.
`measurable_out_of_invariant_complex` descends each function to the quotient.
Haar measure uniqueness expresses the supplied measure as a finite
scalar multiple of the canonical Haar measure. The same scaling applies
to the discrete quotient measure, which is finite by
`isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive`.
The common pointwise bound yields `MemLp` and bounds the integral of the
squared norm by the quotient volume times the square of the bound.

## Mathematical provenance

The theorem is derived; neither source states it. The family inequality
is Arthur's Proposition 13.2(b), equations (13.5)–(13.6), and Lemma 1.4
of Arthur 1980, both for one fixed truncation parameter. The version with
one differentiation order, one set of words and one constant for all
truncation parameters of a root-bounded set beyond a threshold is
`NormOneFamilyEstimateOnStatement` (module
`Langlands.Global.ArthurNormOneFamilyEstimateOnStatement`); its
conclusion is the theorem `exists_isNormOneFamilyEstimate_on` of
`Langlands.Global.ArthurNormOneFamilyEstimateProof`, used above. The Markdown of
`Langlands.Global.ArthurNormOneFamilyEstimateOnProof` compares that
proof with Arthur's: the constants are made common through the bounds on
the simple roots, and the sum over rational cosets is bounded with a
constant independent of the truncation parameter in place of Arthur's
counting bound.

The one-point specialization and the passage to the finite-volume
quotient follow the proof of `normOneTruncationFamilyUniformL2Bound`
(module `Langlands.Global.ArthurTruncationUniformFamilyL2Bound`), which
treats one fixed truncation parameter; here the constants of the
estimate, and hence the bound, are common to all parameters of the set.

- J. Arthur, *A trace formula for reductive groups II: applications of a truncation operator*
  (1980), `arthur-1980-trace-formula-reductive-groups-II`, Lemma 1.4 and its proof, printed
  pp. 95–97 (PDF pp. 10–12). SHA-256 `12f250ae40730909b8cc1e9c0d679840fd0e57676f2772800f8688c125b6440f`.
- J. Arthur, *An introduction to the trace formula* (2005),
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, Proposition 13.2(b),
  (13.5)–(13.6), printed p. 71 (PDF p. 83), and the outline of its proof, printed
  pp. 71–73 (PDF pp. 83–85).
  SHA-256 `88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.
