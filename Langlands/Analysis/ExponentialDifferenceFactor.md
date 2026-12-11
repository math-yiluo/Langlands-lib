# The factor of the exponential difference

For an element \(X\) of a real Banach algebra, `expDifferenceFactor` defines
\(B(X)=\int_0^1\exp(tX)\,dt\). It is continuous, \(B(0)=1\), and the
fundamental theorem of calculus gives
\(\exp(X)-1=B(X)X=XB(X)\). Openness of the units makes \(B(X)\) invertible
on a neighborhood of zero.

For an endomorphism \(T\) of a finite-dimensional real normed vector
space in this neighborhood, \((\exp(T)-1)^n=B(T)^nT^n\) for every \(n\).
The left factor is invertible, so the kernel equals that of \(T^n\).
Taking the union of these kernels identifies the generalized fixed space
of \(\exp(T)\) with the generalized zero eigenspace of \(T\).
