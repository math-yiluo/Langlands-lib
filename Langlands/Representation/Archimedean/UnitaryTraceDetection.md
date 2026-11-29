# Trace detection in an irreducible unitary representation

`UnitaryTraceDetectionStatement` says that for a topologically irreducible unitary representation \(\rho\) on a complex Hilbert space and a nonzero trace-class operator \(T\), some group element \(g\) satisfies \(\operatorname{tr}(\rho(g)T)\ne 0\). The group can be arbitrary. The statement uses bounded operators and imposes no continuity condition on \(g\mapsto \rho(g)\).

The proof factors \(T=UV\) into Hilbert–Schmidt operators. For a Hilbert basis \(b\), the sequences \(x_i=Ub_i\) and \(y_i=V^*b_i\) belong to the Hilbert direct sum of copies of the representation space. Hilbert–Schmidt cyclicity identifies \(\operatorname{tr}(BT)\) with \(\langle y,\operatorname{diag}(B)x\rangle\) for each bounded \(B\).

If all the group translates have zero trace, \(y\) is orthogonal to the closed span of the diagonal orbit of \(x\). This span and its orthogonal complement are invariant under the diagonal unitary action, so its orthogonal projection commutes with that action. Each coordinate block of the projection commutes with \(\rho\), and the bounded Schur lemma makes it scalar. The projection therefore commutes with \(\operatorname{diag}(B)\) for every bounded \(B\), as checked on the dense span of the single-coordinate vectors. Consequently \(\operatorname{tr}(BT)=0\) for every \(B\). With \(B=T^*\), the diagonal of \(BT\) consists of the squared norms \(\|Tb_i\|^2\). Some term is positive because \(T\ne 0\), giving a contradiction.

This is the Hilbert direct sum argument for the trace pairing of the bicommutant of an irreducible unitary action. It is used to choose an archimedean test with a nonzero twisted trace by translating a test with nonzero integrated action.
