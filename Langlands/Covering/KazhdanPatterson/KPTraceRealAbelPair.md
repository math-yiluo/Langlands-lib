# Abel comparison for the real radial pair

Let `C : RealSpinCover m G` be a real central cover with lifted triangular
coordinates and compact spin subgroup. Use the linear test `realSource m c`
and the cover test `C.test (realTarget m c)` of `KPTraceRealRadialPair` and
`KPTraceSpinTest`. Take a Haar measure on the linear group and a two-sided
Haar measure on $G$, with the latter group locally compact, Hausdorff and
second countable. Write $B_n$ and $D_n$ for the Abel transforms of the
respective convolution powers with $n+1$ factors, using `realUnipotentVolume`
and `RealTriangularLift.linear` for the linear coordinates.

`RealSpinCover.exists_abel_realPair_powers` proves that some $a>0$ works for
all thresholds $c$, indices $n$ and logarithmic diagonals $t$ in

$$
\sqrt{(\prod_i e^{t_i})^{m-1}}\, B_n(t)=a^n D_n(2t).
$$

The multiplier on the left is `RealTriangularLift.detFactor`. It is the
correction in `realRadialPair_eq` evaluated along the linear upper triangular
fiber. For a single factor, use this identity with `abel_double` and the
spin polar coordinate of the lifted upper triangular matrix. This gives
`RealSpinCover.abel_realPair`. For all powers, multiplication by the determinant
factor preserves the convolution recursion by multiplicativity in additive
coordinates. Apply the linear and spin recursions of `KPTraceRealAbelPowers`
and `IsRealAbelSequence.double`. If their respective convolution constants
are $b,d$, the resulting $a$ is $b/(2^m d)$.
