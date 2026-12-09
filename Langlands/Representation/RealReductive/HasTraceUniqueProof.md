# Uniqueness of the trace at a test function

`Langlands.RealReductive.hasTraceUnique` proves `HasTraceUniqueStatement`.
The two `HasTraceOn` witnesses give continuous linear operators whose values
at every vector are the same Bochner integral over the given subgroup.
`ContinuousLinearMap.ext` identifies the operators, so their prescribed
`operatorTrace` values agree. The argument applies to any test and measure
already admitting both witnesses.

Knapp, *Representation Theory of Semisimple Groups* (1986), §X.1,
printed pp. 333–334, describes the ordinary character as the trace of the
integrated operator. The uniqueness proved here follows from the
vectorwise integral in `HasIntegratedOperator`. The retained source is
`knapp-1986-representation-theory-semisimple-groups`, with SHA-256
`a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`.
