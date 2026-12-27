# Central transfer with two Jordan orbital integrals

For $x^2=\varepsilon^2=1$, `JordanMeasure` consists of a nonzero right-invariant measure, finite on compact sets, on the left quotient by the centralizer of $J(x,\varepsilon)=\begin{pmatrix}x&\varepsilon\\0&x\end{pmatrix}$. The constructor `ofCompatible` retains a specified compatible quotient measure. The choice `normalized` uses `chartVolume`, whose compatibility for a suitable centralizer Haar measure is proved in `RealConeHaar`.

For such a measure $A$, `A.orbit f` is the ordinary orbital integral of the group test $f$ with respect to $A$. Write $s_A$ for `A.scale`, the mass over the logarithmic unit square viewed in $\mathbb C$. The results `integrable`, `scale_ne_zero` and `orbit_eq` in `JordanMeasure` apply `integrable_orbit`, `quotientScale_pos` and `orbitalIntegral_eq` to show convergence, nonvanishing of this scale and the identity $O_A(f)=s_A\,\mathrm{form}_{x,\varepsilon}(f)$. For the normalized choice $s_A=1$.

## The value at the centre

Let $d$ be a real nonsquare. At a torus point $z_0$ of zero imaginary part, take $x=\operatorname{Re}z_0$. Choose $A$ for $\varepsilon=1$ and $B$ for $\varepsilon=-1$ independently. With $F=$ `factor μ dt L t`, `testTransfer_orbits` proves

$$T(f)(z_0)= F\left(\frac{O_A(f)}{s_A}-\frac{O_B(f)}{s_B}\right).$$

`realTransfer_orbits` specializes this to the real transfer with $L=\mathrm{normWeight}(d,a)\,i$. These are the central identities in `RealConeTransfer` after division by the two nonzero scales.

## Simultaneous interpolation

`orbitalEndpoint` pairs $pO_A+mO_B$ on group tests with $c$ times evaluation at $z_0$ on torus tests. Let $S$ consist of points with nonzero imaginary part. For every finite collection of tests on either side, a common finite linear combination of the regular rows over $S$ gives these endpoint values if and only if

$$p=cF/s_A,\qquad m=-cF/s_B,\qquad c=0\ \text{or}\ z_0\in\overline S.$$

Indeed `orbitalEndpoint_eq` replaces $p,m$ by $p s_A,m s_B$ in the cone endpoint. `orbital_interpolates_iff` then applies `interpolates_iff` from `RealConeInterpolation` and divides the two coefficient identities by their respective scales.
