# Trace class from one cuspidal place

`kpTraceLinearSlices` requires that all two-sided slices of an adelic function through a given finite place have vanishing constant terms. For an integrable adelic test satisfying this condition, `kpTraceLinearSlices.traceClass` proves that the canonical integrated operator is trace class on the full automorphic space and has cuspidal image.

The image assertion follows from `generalLinear_canonicalIntegratedAction_mem_cuspidal`. The cuspidal subspace is a closed subrepresentation of the isometric right action. Its orthogonal projection therefore commutes with every translate by `starProjection_map_comm`, and then with the integrated operator by compact support and continuity. Since projection fixes the image, the full operator factors as projection onto the cuspidal subspace, followed by the compressed operator and inclusion. `kpCanonicalCuspidalCompression_traceClass` and the trace class ideal property finish the proof.
