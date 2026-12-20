# Splitting a quotient diagonal in a unitary model

Let \(U:L^2(X,\tau)\simeq E\) be unitary. `HasPeriodRows U S k` means that
\(k:X\to E\) is continuous and for every \(v\in E\), \(U^{-1}Sv\) has the
representative \(x\mapsto\langle k(x),v\rangle\). This is the row condition
of `HasContinuousDiagonal` transported to the space on which the spectral
projection acts. `HasContinuousDiagonal.exists_periodRows` transports such
rows by applying \(U\). If \(k,m\) represent \(S,T\), then `HasPeriodRows.diagonal`
constructs a continuous diagonal of \(U^{-1}ST^*U\) with value
\(\langle k(x),m(x)\rangle\), using the row \(U^{-1}Tk(x)\).

For a separable Hilbert space, a Hausdorff Borel domain and a measure finite
on compact sets, `HasPeriodRows.cutoff` obtains square integrability from a
uniform bound on each compact set. Let \(P\) be the orthogonal projection
onto a complete subspace of \(E\), commuting with \(T^*\), and assume
\(ST^*P\) is trace class. On a compact set \(D\), `HasPeriodRows.split` gives
\[
\int_D \langle k,m\rangle\,d\tau =
\operatorname{tr}(1_D U^{-1} ST^* P U) +
\int_D \langle (1-P)k,(1-P)m\rangle\,d\tau .
\]
The proof adapts `cutoff_rows_split` by restricting each row operator to
the subspace and its orthogonal complement. `HasCutoffRows.trace` identifies
the projected integral with a trace between two indicators. The adjoint of
the unitary is its inverse, so the middle operator is \(U^{-1}SPT^*U\).
Commutation moves the projection to the right, and trace cyclicity removes
one indicator. Orthogonal decomposition gives the remaining integral.

For measurable cutoffs whose omitted measure tends to zero, `periodTrace_tendsto`
combines `kpIndicator_trace_tendsto` with unitary invariance of the trace.
Thus the first term tends to \(\operatorname{tr}(ST^*P)\). No asymptotic for
the orthogonal complement is assumed or proved here.
