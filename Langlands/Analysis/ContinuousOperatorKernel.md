# Continuous operator-valued kernels

For a continuous kernel \(B:X\times X\to\mathcal L(E)\) on a compact space
with a Borel probability measure \(\mu\), `continuousOperatorKernelProfile`
maps \(v\in L^2(X,\mu;E)\) to the continuous function
\[
  x\longmapsto\int_X B(x,y)v(y)\,d\mu(y).
\]
Continuity follows from continuity of parameter-dependent bilinear
integrals on compact support. The row estimate against the integrable
norm of \(v\) gives the bound \(\|B\|_\infty\|v\|_{L^2}\), using
\(\|v\|_{L^1}\leq\|v\|_{L^2}\). When the source or coefficient space is
second countable, `continuousOperatorKernel` takes the \(L^2\) class of
this profile.
