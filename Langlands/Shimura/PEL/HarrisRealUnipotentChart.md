# Exponential coordinates on the real unipotent radical

The homeomorphism `harrisRealUnipotentExp` identifies the positive real Witt Lie
subalgebra with the kernel of the real parabolic projection. It uses the
distinguished Witt chart of the signature \((r+1,1)\) factor and the compact
factors at the other real places. The forward map is the real group exponential.
On the underlying real tensor algebra it sends \(X\) to \(1+X+\frac12X^2\).
The inverse sends a point with underlying unit \(U\) to
\((U-1)-\frac12(U-1)^2\).

The coordinates follow from the three Witt weights and the kernel logarithm in
`HarrisRealParabolicKernel`. A positive matrix entry strictly raises weight, so
the product of three positive directions is zero. At each other real place a
positive direction is zero by definition. Thus the exponential truncates after
the quadratic term. Its value has Witt line character, multiplier, and middle
block equal to one, and has identity coordinates at the other real places. The
kernel logarithm gives a positive Lie preimage for every point of the kernel.
Substituting the truncated exponential into the quadratic logarithm recovers
the original direction. Continuity follows from continuity of the exponential
and of the polynomial in the underlying unit.
