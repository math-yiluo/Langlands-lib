# Anti-genuine square tests at infinity

`kpArchTestSquare_spec` proves `KPArchTestSquareStatement`. The integral argument generalizes the autocorrelation calculation in `Langlands.TraceFormula.ArchimedeanCharacterKernels` to a Lie group with a left Haar measure and a jointly continuous unitary action. The finite averaging argument imposes the required transformation law.

For a smooth compactly supported test $s$, changing variables under inversion in the convolution defining `kpManifoldCorrelation` gives
$$
 r(x)=\int\overline{s(y)}s(yx)\,d\mu(y).
$$
The integrated operator $T(s)$ has adjoint acting by the integral of $\overline{s(y)}\pi(y^{-1})$. This follows by pairing with arbitrary vectors, using unitarity and integrating continuous compactly supported vector functions. For `integrated_kpManifoldCorrelation`, the change of variables $(y,x)\mapsto(y,yx)$ preserves product Haar measure. Thus $|s(y)s(yx)|$ is integrable, and after multiplication by $\pi(x)v$ we still have integrability by the invariant norm. Fubini and left translation in $x$ give $T(r)=T(s)^*T(s)$.

The finite average has terms $\varepsilon(a)r(j(a)x)$. Right multiplication by $b$ permutes the indices and gives the factor $\varepsilon(b)^{-1}$ when $x$ is replaced by $j(b)x$. The integrated left translate in each term acts by $\pi(j(a)^{-1})T(r)$, so genuineness cancels its scalar against $\varepsilon(a)$. Normalization by the group order gives $T(r)$ on every such representation.
