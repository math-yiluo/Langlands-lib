# Essential square-integrability of genuine segment heads

`Langlands.KazhdanPatterson.kpSegmentEssentialSquareIntegrability` proves
`Langlands.KazhdanPatterson.KPSegmentEssentialSquareIntegrabilityStatement` at universe `u`.
For a Kazhdan–Patterson segment of parameter-`c` covers with an irreducible quasicuspidal
genuine base and a positive reducibility step, every realization of a segment head, at any
character of the actual centre, is essentially square-integrable modulo that centre for every
Haar measure on the centre quotient. This is the final clause of Kaplan, Lapid and Zou,
Proposition 7.2. [Kaplan–Lapid–Zou, Proposition 7.2](https://doi.org/10.1090/ert/659)

## Proof

The theorem applies `kpSegmentEssentialSquareIntegrability_of_formulas` from
`KPSegmentSquareIntegrabilityAssembly` to four proved statements:

- `kpCasselmanSufficiency`, the covered Casselman sufficiency criterion;
- `kpSegmentJacquet` (module `KPSegmentJacquetProof`), the Jacquet module formulas of
  `KPSegmentJacquetStatement`, of which the vanishing and terminal-first formulas are used;
- `kpSegmentSocleHead`, the constituent formulas of `KPSegmentSocleHeadStatement`;
- `kpMetaplecticTensorProduct`, existence of metaplectic tensor products.

The assembly module describes how these combine: the inducing tensors of
`KPSegmentInducingData` and the head formula give heads of the terminal and initial intervals
at every block boundary, the Jacquet formulas give strict normalized Jacquet tests at every
maximal cut, and the sufficiency criterion turns these into square-integrability modulo the
centre.
