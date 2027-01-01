# Smoothing the ordinary discrete series character

Write $H=R.\mathrm{zeroGroup}$ and use a Haar measure $\mu$ on $H$. All tests have trivial split character. For an oriented class $X$ write $\pi=X.\mathrm{out}.\mathrm{val}$ and $\Theta=\mathrm{classCharacter}(X)$. The construction uses the ordinary regular character already attached to this class. It makes no choice of a lift to the reflection component.

For a test $k$, `smoothedClassCharacter` is the scalar
$$
 S_k(z)=\int_H k(x)\Theta(zx)\,d\mu(x).
$$
Under `R.IsConnectedRealPoints`, `smoothedClassCharacter_spec` gives absolute convergence and $S_k(z)=\operatorname{tr}(\pi(z)\pi(k))$. Indeed the inner type property allows the translated test $x\mapsto k(z^{-1}x)$. Its integrated operator is $\pi(z)\pi(k)$ by left invariance. Applying the ordinary character identity to this test proves the assertion.

With a compact Cartan we have $H=G$ via `compact_zeroGroup` and the representation is unitary. Put $a=\alpha(-1)$ for the automorphism associated to the reflection and assume that $a$ is continuous. The function `characterKernel` is
$$
 K_k(g,y)=S_k\big(a(gy)g^{-1}\big).
$$
Here `fullSliceEquiv` returns the argument of $S_k$ to $H$. Both $S_k$ and $K_k$ are continuous, the latter jointly in $(g,y)$. For each $g\in H$, `traceKernel_character` computes the ordinary operator kernel of `ProductRealRotationTraceKernel` by an absolutely convergent integral
$$
 \mathrm{traceKernel}(f,k,g)=\int_H f(y)K_k(g,y)\,d\mu(y).
$$

The analytic input is the trace expansion in `RealTraceExpansion`. For any unitary Hilbert representation $\tau$ and trace-class $T$, `continuous_trace_action` expands $\operatorname{tr}(\tau(y)T)$ in continuous matrix coefficients bounded by a summable sequence $\|z_i\|\|x_i\|$. In `trace_integrated_right`, multiplication by $f(y)$ gives a summable bound on the integrals of the absolute values, with additional factor $\int_H |f|$. Integrating the coefficients gives the trace of $\tau(f)T$, equal to the trace of $T\tau(f)$ by cyclicity.

Apply this to $\tau=\pi\circ a$ and $T=\pi(g^{-1})\pi(k)\pi(a(g))$, which is trace class by the ordinary character property and the ideal property. Cyclically moving the last factor of $\tau(y)T$ to the front gives the product $\pi(a(gy)g^{-1})\pi(k)$. This proves the formula with the indicated order of factors. The argument does not interchange integration over all translating elements $g$ with the test integral in $y$.
