# Linear cuspidal trace weights at fixed norm

For an ambient bounded operator $B$ and real labels $d(S)$ on the split-centre-trivial cuspidal realizations, `kpLinearTraceWeight` assigns the trace of the compression to $S$ when $d(S)=t$. It assigns zero to the other realizations and to classes outside the image. This construction allows an arbitrary label function. Identifying the labels with the required infinitesimal norms and computing the individual test traces are separate steps.

The injection of realizations into positive-rank classes makes extension by zero unambiguous. If the full cuspidal compression is trace class, `kpLinearCompression_hasSum` gives a summable family of traces. Restricting it to the fibre and extending by zero preserves summability.

Assume also that the image of $B$ is fixed by the spherical subgroup at each place outside $V$. Orthogonal projection to an invariant realization commutes with the unitary action, so the compressed image is fixed there as well. A nonzero trace weight then gives a nonzero compression, hence `KPLinearSupport` by the closure criterion. In particular its parameters are unitary. The spherical test bound gives absolute summability with any finite product of outside Hecke eigenvalues.

Finally `kpLinearTraceWeight_hasSum_spherical` identifies this class sum with the unconditional sum over the selected realizations of the traces after applying the local Hecke operators. The proof pulls back along the class injection and uses `kpLinearClosureHecke_trace` term by term.
