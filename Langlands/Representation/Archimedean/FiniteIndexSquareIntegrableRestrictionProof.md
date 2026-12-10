# Proof of square-integrability under finite-index restriction

`Measure.IsHaarMeasure.comap` gives Haar measure on the open subgroup. The
finite-index unitary restriction theorem gives a closed invariant subspace with
irreducible action. Continuity and unitarity pass to this restricted action.

A coefficient on the subspace is the ambient coefficient of the same two
vectors composed with the inclusion \(H\hookrightarrow G\). This inclusion is a
measurable embedding. It pushes the pulled-back measure forward to
\(\mu|_H\), so `MeasurableEmbedding.memLp_map_measure_iff` reduces square
integrability to restriction of the ambient \(L^2(G,\mu)\) coefficient to
\(\mu|_H\).
