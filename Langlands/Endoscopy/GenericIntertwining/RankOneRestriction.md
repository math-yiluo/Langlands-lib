# Weyl integrals in rank-one coordinates

This is a sufficient geometric criterion for a simple step of the multiplicativity argument in AGIKMS, arXiv:2410.13504v3, §§2.1, 2.6–2.7. It connects the weak integrals of `WeylStepIntegral` to the nonarchimedean calculations in `MonomialSplit` and `MonomialUnitary`.

Let $H$ be the group in which the inner integral is taken, with source and target radicals $N,N'$ and representative $w$. A `RankOneChart` uses a homomorphism $\iota:R\to H$ from the rank-one group. It takes the representative $v$ to $w$ and the root coordinates $n(t)$ into $N'$. Projection of $\iota(n(t))$ to the left quotient by $wNw^{-1}\cap N'$ must carry the coordinate measure to the prescribed quotient measure. This does not require an inverse on the quotient.

For a smooth dual test $\ell$ of the inducing representation, put $i(f)(g)=\ell(f(\iota(g)))$. Suppose $j$ represents the weak Weyl integral of $f$ at every point. `RankOneChart.weyl` tests the descended integrand against $\ell$, pulls back scalar integrability by the measure identity, and uses the descent law to obtain

$$
i(j)(g)=\int i(f)(v^{-1}n(t)g)\,dt.
$$

`jacquet` gives a separate change of variables for any absolutely convergent scalar Jacquet integral with a compatible parametrization, allowing its long representative to differ from $v$. `JacquetValue` records absolute convergence and the scalar value in these coordinates.

`InversionField.HasRankOneChart` allows either of two sets of data for one $f,j$ and two specified values $z,z'$. The parameter is $s=mt$ with $m$ the positive integer in the given `ShahidiStep`. Both cases require the prescribed list of inversion fields, the grades induced with the conjugate character, membership of $i(f)$ in the indicated normalized induction and the Jacquet integral $z$ on $f$. For the target they require the Jacquet value $(\phi(u)-1)z'$ on the difference $j(\cdot\,\iota(n_u))-j$, where $n_u$ has simple coordinate $u$ and $\phi$ is the original trace character. Thus one can use target equivariance and convergence on a difference without requiring convergence on $j$.

* In `SplitChart` the group is $\mathrm{SL}_2(F)$, the inducing character is unitary and $0<\Re s<1$. The intertwiner uses `shahidiWeyl` and the Jacquet integral uses `sl2Weyl`. The shift is the one chosen by `SL2.stableOmega`. Reversing the subtraction in the integral also reverses the denominator. This recovers $z'$ as the stable value.
* In `UnitaryChart` the quadratic tower gives $\mathrm{SU}(2,1)$, the two inducing characters are unitary and $0<\Re s<1/2$. The two grades use `inducingChar` and the restriction multiplied by the quadratic norm sign. The root measure is the product of the self-dual measures on the top field and the trace-zero line. Fubini gives central integration first in all three integrals. Any shift with $\phi(u)\ne1$ yields $z'$ by `SU21.regularWhittaker`.

`InversionField.restriction` now applies the corresponding strip identity to $i(f)$ and proves $C(t)z'=z$ with the (S1′) coefficient of the step, including the conjugate Weyl constant. This is conditional on the chart and the weak Weyl integral. It neither constructs the homomorphisms for a particular ambient group nor supplies analytic continuation for that group.
