# Logarithmic heights and lifted points in a shifted Siegel chamber

`simpleLogHom` packages a logarithmic simple-root coordinate as a homomorphism from the positive torus into the reals written multiplicatively. Its power law allows the fundamental rays to be lengthened.

`StandardParabolicFamily.siegel_bound_of_chamberSum` transfers estimates on a nonnegative chamber to norm-one Siegel sets under a proper group homomorphism $\pi:E\to G(\mathbb A)$. It is a geometric consequence of the torus factorization in `AdelicSiegelPointTorusFactor`, the fundamental rays in `AdelicSiegelSplitRays` and the logarithmic height estimate in `AdelicSiegelRayDecay`.

Fix the Siegel torus and write $h(a)$ for half the sum of the logarithmic simple-root coordinates. Consider all $x$ with $\pi(x)=a w$, where the coordinates of $a$ are nonnegative and $w$ belongs to a compact set. Suppose a continuous function on $E$ satisfies, for each such compact set and every natural $d$,

$$
 |f(x)|(1+h(a))^d \le B\sqrt{\delta(a)}.
$$

In proving this bound one may assume boundedness of $f$ for bounded $h$. Then for any fixed weak Siegel set with compact right enlargement, at every lift of a norm-one Siegel point of torus coordinate $a$ one has

$$
 |f(x)|\,\operatorname{adelicLogHeight}(\pi(x))^d \le B'\sqrt{\delta(a)}.
$$

The lemma `exists_long_siegelFundamentalRays` raises each fundamental generator to a power with any prescribed lower bound on its diagonal log coordinate. The powers still come from the relevant split components. In `exists_chamberPoints_of_siegelPoint` the product of such generators shifts the whole weak chamber into the nonnegative one. The inverse shift multiplies the compact right factor on the left.

On the nonnegative chamber each simple-root logarithm is at most $2h$. The torus height bound therefore controls the logarithm of the representation height by a constant times $1+h$. Bounded $h$ puts the torus images in a compact height sublevel. Multiplying by the compact right factor and using properness gives `exists_compact_chamberSum`, hence the necessary boundedness by continuity. The source norm is at most the representation height, and compact right translation changes logarithmic height by at most a constant factor. This gives `exists_adelicLogHeight_le_chamberSum`. Multiplicativity of the square root of the modulus absorbs the fixed shift into the final bound.
