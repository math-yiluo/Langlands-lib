# Removing a sequence of archimedean traces

`KPTracePowerValues R u m` records a power expansion

$$
u(k)=\sum_{z\in\mathbb C}m(z)z^{k+1}\qquad(k\geq 0)
$$

with natural multiplicities supported on real $z$ with $|z|\leq R$. Each sum is a `HasSum`. The definition allows zero in the support. The theorem `of_operator` sets $m(0)=0$ and takes the dimensions of the nonzero eigenspaces of a symmetric trace-class operator of norm at most $R$. The power expansion follows from `TraceFormula.CompactOperatorTraceReplacement` by compressing the identity, whose finite-dimensional trace is the dimension.

`isolate` treats a linear sequence $u$ and an arbitrary family $v_i$ with multiplicities $m,n_i$ and one common spectral bound. Suppose $\sum_i b_i v_i(k)=a u(k)$ with `HasSum` for every $k$. Then for each nonzero $z$ one has

$$
\sum_i b_i n_i(z)=a m(z)
$$

again with `HasSum`. Indeed the terms defining $v_i(1)$ are nonnegative real numbers, so the comparison at $k=1$ gives absolute summability of the double family $b_i n_i(z)z^2$. Multiplication by any fixed power of $z$ preserves this property by the common bound. Interchanging sums gives vanishing of every moment of the difference of the two masses weighted by $z^2$. Polynomial separation on the compact interval, via `zero_of_moments` in the same trace replacement module, gives pointwise vanishing. Division by $z^2$ yields the assertion.

`extract` applies this calculation to an entire family of finite tests $x$. Given fixed nonzero $p,q$ and comparisons

$$
\sum_i q B(x,i) v_i(k)=p A(x) u(k),
$$

one nonzero $u(k)$ supplies a nonzero $z$ with $m(z)\ne0$. The same multiplicities $n_i(z)$ and scalar $d=q/(p m(z))$ then give $\sum_i n_i(z)(d B(x,i))=A(x)$ for all tests. This is the numerical step for passing from a comparison with archimedean powers to one with just the finite distributions. It assumes the comparisons for those powers.
