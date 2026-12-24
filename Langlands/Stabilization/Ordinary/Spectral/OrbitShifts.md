# Smooth translations along Weyl orbits

The multiplier variables in Arthur, *A stable trace formula III*, §4,
pp. 44–46, motivate an analytic test for the strip of Lemma 4.1. The
construction here realizes the exponential sums of `OrbitGrowth` up to a
smoothing factor. Let $W$ be a finite group acting by linear isometries
on a finite-dimensional real inner product space $V$.

If $f$ is smooth, invariant and supported in the closed ball of radius
$N$, `orbitShift` gives
$$ f_{v,n}(x)=\sum_{w\in W}f(x-nwv). $$
This is smooth, invariant by reindexing, and supported in the closed ball
of radius $N+n\|v\|$ by the triangle inequality. By integrating the finite
sum and translating each variable, `BoundedTest.laplace_orbitShift` gives
$$ \widehat f_{v,n}(z)=\widehat f(z)\sum_{w\in W}\exp(z(wv))^n $$
for every continuous real-linear $z:V\to\mathbb C$, using the positive
exponent in the Fourier–Laplace transform.

For any one $z$ and any $N>0$, `exists_smoothing` constructs a nonnegative
real-valued $f$ as above with $\operatorname{Re}\widehat f(z)>0$. On a
sufficiently small ball about the origin, $\operatorname{Re}\exp(z(x))$
is positive by continuity. Sum a smooth nonnegative bump supported in
that ball and equal to one near zero over the action of $W$. The real
part of the integrand is nonnegative and is positive at zero. Its integral
is therefore positive.
