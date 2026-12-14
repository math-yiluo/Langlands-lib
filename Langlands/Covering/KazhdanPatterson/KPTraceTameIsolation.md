# Isolation using the tame word traces

For a decomposition of the discrete spectrum of a KP trace cover, `KPTraceCoverData.tameTraceIndex` retains the genuine discrete summands with a common nonzero vector fixed by all the specified outside tame splittings. Its definition uses the decomposition and the level, independently of the test operators.

`KPTraceCoverData.tameWordIsolation` identifies a selected linear compression weight with a convergent sum of normalized covering compression traces. The sum runs over the indices whose tame Satake characters agree with the chosen linear class outside the finite set. The hypotheses include the following.

* The linear operator has spherical range outside the set, and its cuspidal compression is trace class. Its word traces use a fixed selector $d(S)=s$.
* The covering quotient measure is finite and right invariant, with an orthogonal decomposition spanning the discrete part. The covering operator is trace class with genuine discrete range fixed by the outside splittings.
* For every word, including the empty word, the selected linear trace equals the covering word trace multiplied by the same complex scalar $q$. The local covering tests use the given Haar measures and elements of the local multiplicative groups.

The proof combines `tameWordTrace` with `kpTraceLinearWord_hasSum`. The support and fixed-vector lemmas for `kpDiscreteTraceWeight` show that terms outside `tameTraceIndex` vanish. The operator bound on nonzero covering terms passes to the scaled weights. These are precisely the inputs to `kpTraceWordComparison.fiber`, which isolates the indicated sum. The result is conditional on the word trace equalities and does not assert local character lifting.
