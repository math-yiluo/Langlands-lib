# Square integrability from a finite quotient of a linear system

Square integrability here means Lebesgue square integrability on the ray
\((1,\infty)\); `halfLineL2Submodule` is the subspace of functions
\(\mathbb{R}\to\mathbb{C}\) with this property.

Let \(V\) be a complex vector space, \(A\) a complex endomorphism of
\(V\), \(a\) a real number, and \(x\mapsto w_x\) a complex-linear map
from \(V\) to functions \(w_x:\mathbb{R}\to\mathbb{C}\) with
\(w'_x(t)=a\,w_x(t)-w_{Ax}(t)\) at every real \(t\). Let
\(q:V\to Q\) be a complex-linear surjection onto a finite-dimensional
space with \(q\circ A=T\circ q\) for an endomorphism \(T\) of \(Q\).
Assume:

- \(w_x\) is square integrable on \((1,\infty)\) whenever \(q(x)=0\);
- for every \(x\), every \(\eta>0\) and every \(B\ge 1\), some
  \(t\ge B\) satisfies \(|w_x(t)|\le e^{\eta t}\);
- every eigenvalue of \(T\) has real part different from \(a\).

Then every \(w_x\) is square integrable on \((1,\infty)\). The ray matters:
for \(V=Q=\mathbb{C}\), \(q=A=T=\mathrm{id}\), \(a=0\) and
\(w_x(t)=x e^{-t}\), all hypotheses hold, but \(w_1\) is not square
integrable on the whole line.

For a vector projecting to the generalized \(\lambda\)-eigenspace, the
equation has scalar coefficient \(a-\lambda\) and forcing
\(-w_{(A-\lambda)x}\). The quotient image of \((A-\lambda)x\) is killed
by one fewer power of \(T-\lambda\). Induction starts on the kernel and
uses the scalar square-integrability estimate on \((1,\infty)\) at each step. The images
of the vectors giving square-integrable functions form a subspace and
contain all generalized eigenspaces. They therefore span the quotient.
Subtracting a square-integrable lift reduces any vector to the kernel.
