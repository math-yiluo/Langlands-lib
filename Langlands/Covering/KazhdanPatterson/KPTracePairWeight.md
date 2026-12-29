# Weyl weights for descent to a block of size two

Let $d=\operatorname{diag}(y,v)$ have real blocks of sizes $k$ and $2$, with $k>0$. Write $W(x)=\sqrt{|D(x)|}$ for the square root of the absolute Weyl discriminant, and $\delta$ for the positive half-modulus of the standard parabolic. The internal normalization `realPairTransform` comes from changing variables on the unipotent radical $N$. For a measure $\mu$ on the orbit of $y$ and Haar measure $\eta$ on $N$, its value at $w$ is

$$
 W(y^m)\delta(y^m,w^m)\int\!\int T(t,w,n)\,d\eta(n)\,d\mu(t).
$$

`RealPairDisplacement` requires continuity of the radical slices and a factorization of $F(n^{-1}\operatorname{diag}(t,w)n)$ through displacement for $\operatorname{diag}(t^m,w^m)$. When $d^m$ is regular semisimple, the Levi discriminant formula separates $W(d^m)$ into its two block weights and the square root of the absolute relative discriminant. The latter is the factor on the left of `integral_realParabolicDisplacement`. Applying this identity on each pair of conjugacy classes leaves the half-modulus, which is constant there by multiplicativity. `RealPairDisplacement.orbital` integrates the result, leaving $W(v^m)$ outside the orbital integral of the transform.
