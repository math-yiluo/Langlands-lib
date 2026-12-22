# Transport and cancellation of centralizer measures for the regular elliptic sum of SL₂

The module `Langlands.Stabilization.Elliptic.SL2.MeasuresProof` proves
[`MeasuresStatement`](Measures.md) as the theorem
`Langlands.Stabilization.Elliptic.SL2.measures`, without hypotheses.

## Proof

The statement has three parts: volume data with masses `dg.covolume = 1` and
`(V E).covolume = 2`; for every ambient volume `dg` and all torus volumes `V`, orbital
data `M : OrbitalData I dg` with `M.Transported V`; and, for two such data, equality of
the weighted orbital values and of the regular elliptic sums.

- [`MeasuresCancellation`](MeasuresCancellation.md) proves the first and third parts and
  reduces the statement to the second: `measuresStatement_of` derives
  `MeasuresStatement` from the existence of transported orbital data for every number
  field, presentation, trace index, ambient volume and torus volumes.
- [`TransportedOrbitalData`](TransportedOrbitalData.md) constructs the transported
  orbital data: `exists_transported` gives them from the hypothesis
  `TransportersExist I`, that every point of the adelic locus of a trace is conjugate
  under `GL₂(𝔸_F)` to the diagonal image of each torus point of that trace. Their
  centralizer measures are the images of the torus measures under the identification of
  the adelic norm-one torus with the centralizer given by a transporter
  ([`TorusCentralizer`](TorusCentralizer.md)), and the image does not depend on the
  transporter or on the choice between the two torus points of the trace
  ([`TransportedMeasures`](TransportedMeasures.md)).
- [`AdelicLocusTransport`](AdelicLocusTransport.md) proves
  `exists_transports_of_mem_adelicLocus`: a point of the adelic locus of the trace of a
  torus point `⟨E, z⟩` is conjugate, by a transporter in `GL₂(𝔸_F)`, to the image of the
  matrix `embed (p E).d z` under the diagonal embedding `F → 𝔸_F`.

`transportersExist` restates the last result in the form `TransportersExist I` through
`transports_base_iff`, and `measures` applies `measuresStatement_of` to
`exists_transported (transportersExist I)`.

## Sources

The normalization of centralizer measures by the measures on the elliptic tori and its
cancellation are those of Labesse and Langlands, *L-indistinguishability for SL(2)*,
§5, pp. 755–756, (5.7), and of Kottwitz, *Stable trace formula: elliptic singular
terms*, §9.6, p. 394, (9.6.1), as cited on the page of
[`MeasuresCancellation`](MeasuresCancellation.md). The Lean proof follows the route
above.
