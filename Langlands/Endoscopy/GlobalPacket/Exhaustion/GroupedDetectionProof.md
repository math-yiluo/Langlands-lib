# Proof of detection by grouped traces of squares

`groupedDetection` proves `GroupedDetectionStatement`, a criterion on an
arbitrary complex Hilbert space that makes no reference to the adelic
quotient. Its two conclusions are the vanishing of \(T_j\) on the
complement of \(W_{ji}\) in \(E_{ji}\) and the membership in \(C\) of
every vector approximated by the squares. Fix one group and write \(T=T_j\), \(A=T^*T\), \(E=E_{ji}\), \(W=W_{ji}\). The orthogonal
complement \(W^\perp\) is taken inside \(E\).

`trace_diagonal` treats a trace-class operator \(D\) on a Hilbert space
whose quadratic form is \(\|Bv\|^2\) for a bounded map \(B\) to a possibly
different space. By `operatorTraceBasis` the real part of the trace is
the convergent sum of \(\|Bb_k\|^2\) over a Hilbert basis. This is
nonnegative. If it vanishes, each term vanishes, so \(B\) vanishes on
the basis and hence on the whole space by continuity.

By `operatorTrace_orthogonalCompression_add` the trace of the compression
of \(A\) to \(E\), less the trace of its further compression to \(W\),
is the trace of its compression within \(E\) to \(W^\perp\). This last
operator is trace class. In its quadratic form both projections can be
removed because the first entry of the inner product lies in both
subspaces. The form is therefore \(\|Tv\|^2\). Applying `trace_diagonal`
with \(B\) the restriction of \(T\) to \(W^\perp\) proves `trace_difference`.
Subtracting the two `HasSum` relations and taking real parts gives a
sum of nonnegative numbers equal to zero. This forces \(T\) to vanish
on every such complement.

For a vector \(x\) and an approximating square in the statement, take
\(y=P_E A x\). For every \(v\in W^\perp\),
\(\langle v,y\rangle=\langle Tv,Tx\rangle=0\), so \(y\in W\) by
closedness. Its ambient image belongs to \(C\), and
\(\|x-y\|=\|P_E(x-Ax)\|\leq\|x-Ax\|\) since \(x\in E\).
Arbitrary accuracy and closedness of \(C\) give the conclusion.
