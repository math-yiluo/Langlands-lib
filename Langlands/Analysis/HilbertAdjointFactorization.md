# Equivariant adjoint factorization through a Hilbert space

Let \(t:V\to H_1\) and \(q:V\to H_2\) be linear maps into complex Hilbert
spaces with \(\|qv\|\le C\|tv\|\). The inequality implies
\(\ker t\subseteq\ker q\), so `linearFactorOnRange` induces a linear map
from the range of \(t\) to \(H_2\). This factors \(q\) through the quotient
of \(V\) by \(\ker t\), identified with the range of \(t\).

`exists_equivariant_adjoint_factor` extends the bounded factor to the
Hilbert closure of the range, then composes its Hilbert adjoint with the
inclusion into \(H_1\). The resulting \(B:H_2\to H_1\) satisfies
\(\langle tv,Bx\rangle=\langle qv,x\rangle\). If the two Hilbert isometries
and an automorphism of \(V\) preserve both maps, the isometry of \(H_1\)
preserves the closure of the range of \(t\). Testing the two candidates
for the translated vector against the dense range of \(t\) in that closure
gives equivariance of \(B\).
