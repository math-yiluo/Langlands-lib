# The real quarter turn on the open simple-root half-space

Let $d$ be the real completion character data of the power-root character. Set $z=n(ν_i-ν_j)$ and $u=d.\mathrm{exponent}/n+ν_i-ν_j$. For a continuous archimedean-smooth section whose flat family satisfies the induced laws, `kpRealQuarterTurnContinuation` constructs the pointwise continuation for the positive quarter turn of a lifted real cotangent chart. It is holomorphic where $\Re(d.\mathrm{exponent}+z)>-1$ and satisfies the cleared local denominator identity with an absolutely integrable kernel where $\Re(d.\mathrm{exponent}+z)>0$.

The proof uses `kpRealPlaceSimpleNormalization` with the signed permutation projecting from the quarter turn. The block lift agrees with the canonical simple-root lift by compatibility of the Borel splitting. The same lift comes from the selected upper splitting by `kpArchimedeanPlaceUpperLift`.

To check absolute integrability, fix the twisted section and an arbitrary adelic argument $g$. In the cotangent coordinate, block invariance and `kpRealAngleCovariance` reduce the kernel to the product of $(\sin θ)^{u+1}$ with the value of the twisted section at $k(θ)g$. This amplitude is continuous, so `HasCotangentAmplitude.integrable` applies when $\Re u>0$. The equality $nu=d.\mathrm{exponent}+z$ identifies both parameter regions.
