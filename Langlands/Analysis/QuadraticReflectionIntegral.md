# Quadratic integrals with a reflection discriminant

For a list $L$ of length $m$, a real symmetric positive definite form $B$ and an amplitude $a$, `reflectionAmplitude` is
$$x\longmapsto \left(\prod_{v\in L}B(v,x)\right)a(x).$$
This weight occurs when the linear factors of a Cartan discriminant are expressed using the vectors dual to the roots. Write $I$ for the [quadratic integral](QuadraticComparison.md) formed with $B$ and an additive Haar measure, and $r$ for the dimension.

## Moving the derivatives

The module proves that the directional derivative operator $\partial_L$ preserves smoothness and, on smooth functions, compact support. It also respects equality near a point. For smooth $f$ and smooth compactly supported $a$, the formula
$$\int (\partial_L f)a=(-1)^m\int f\partial_{\operatorname{reverse} L}a$$
follows by induction from integration by parts for Fréchet derivatives. Each product needed for that theorem is continuous with compact support because the factor coming from $a$ has compact support.

Suppose $L$ satisfies `IsReflectionList B L`. Under [ReflectionGaussianStatement](ReflectionGaussian.md), apply this formula to the reversed list and $f(x)=e^{zB(x,x)}$. Reversal leaves the product of linear factors unchanged. With $z=i/s^2$, `quadraticNormalize_reflection` gives
$$s^{-2m-r}I(\operatorname{reflectionAmplitude}(B,L,a),s)
=\frac{(-1)^m}{(2i)^m}s^{-r}I(\partial_L a,s).$$

## Limit

Assuming also [QuadraticStationaryPhaseStatement](QuadraticStationaryPhaseStatement.md), the change of variables $x=sy$ gives the leading term of the right side at $s\downarrow 0$. Thus `quadraticReflection_limit` gives a nonzero constant times $\partial_L f(0)$ whenever $a$ agrees with $f$ near zero. The constant is independent of the amplitude and equals the ordinary stationary phase constant times $(-1)^m/(2i)^m$.
