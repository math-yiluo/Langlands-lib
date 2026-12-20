# Integral spectral weights from simple ordinary power traces

Let $S$ be a split-centre-trivial cuspidal index. Suppose the smooth compact kernels $g_j$ form `KPTraceLinearPowers` for $S$ with scale $a$, so that the initial operator is nonzero. Write $T_j$ for the infinite operator of $S$ at $g_j$. Assume `KPTraceSymmetricProducts` for $T_1$ and the infinite action.

`kpTraceSimplePowers` proves `KPTraceSimplePowersStatement`. Let $v_i(k)$ have `KPTracePowerValues` with a uniform bound and multiplicities $m_i$. Suppose that for every test index $x$ and every $k\ge0$ the family $bB(x,i)v_i(k)$ sums over $i$ to $A(x)\operatorname{tr} T_{2k+1}$. Then there is one $z\ne 0$ such that for all $x$

$$
\sum_i m_i(z)\,\frac b a B(x,i)=A(x)
$$

in the sense of `HasSum`. In particular the weights $m_i(z)$ are natural numbers, and the scale ratio is explicit.

## Proof

First work in an irreducible unitary representation with trace-class integrated operators. The normalized operator $T=T_1/a$ is symmetric, trace class and nonzero by the scaled convolution law and nonvanishing of $T_0$. The trace of its square is nonzero. `KPTracePowerValues.of_operator` gives the power traces with multiplicities equal to the dimensions of nonzero eigenspaces away from zero. Some nonzero eigenvalue occurs by the second moment. The symmetry of the translated products persists under scalar multiplication, so `KPTraceSymmetricProducts.simpleSpectrum` gives multiplicity one there. The level operator moment identity identifies $\operatorname{tr}T_{2k+1}$ with $a\operatorname{tr}(T^{k+1})$.

Apply this calculation to the infinite factor of $S$. Increase both spectral bounds to their maximum and use `KPTracePowerValues.isolate` at the chosen eigenvalue. The ordinary multiplicity is one, leaving only division by the positive scale $a$.
