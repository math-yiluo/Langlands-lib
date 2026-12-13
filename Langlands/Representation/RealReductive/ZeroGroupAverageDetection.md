# Detection by compact averages and exchange of integrals

These internal lemmas remove smoothing from the constant-term argument. Let
$q:X\to{}^0G$ be continuous on a Borel space with an s-finite measure. Assume
some spherical weight $\Xi_d(q(x))(1+\sigma(q(x)))^{-r}$ is integrable. For
continuous $f$ satisfying `RapidXiDecay d` and a group of inner type, put

$$
F(y)=\int_X f(q(x)y)\,dx.
$$

The compact translate estimate bounds the integrand uniformly on each compact
neighborhood of $y$ by a constant times the integrable weight. Dominated
convergence gives continuity. Multiplication by a restricted smooth kernel
then supplies an integrable product majorant, so Fubini identifies the
kernel integral of $F$ with the integral of `zeroAverage` along $q$.

If all these integrals vanish, $F(1)=0$. Otherwise the real part of
$F(y)/F(1)$ is positive near the identity. The ambient realization is a
topological embedding. Choose a smooth nonnegative ambient bump taking value
one there whose support pulls back into this neighborhood and a compact
neighborhood of the identity. The weighted real part now has positive Haar
integral, contradicting vanishing. This avoids any uniform estimates outside
the zero group.
