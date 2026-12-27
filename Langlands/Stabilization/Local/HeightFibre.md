# The discrete coefficient on a height fibre

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, p. 1206, defines the coefficient at height \(X\) by
integration against the external Fourier phase. In X.7.2, pp. 1228
and 1230, the proper Levi term involves an almost compact test.
`HeightFibre.Statement` justifies evaluating its height coefficients
using compact representatives, before considering the absolute
convergence proposition of X.7.3, p. 1231.

Assume the discrete counting data for the untwisted quotient and
the untwisted induction sources of the proper terms. Fix the levels,
the set of places, an infinitesimal character and an outside Hecke
character. For compact adelic tests \(f,v_i\) and a finite set of
scalars \(z_i\), suppose that
\[
 f(a)=\sum_i z_i v_i(a)\qquad\text{whenever }H(a)=X.
\]
Then the normalized discrete coefficient `atHeight` satisfies
\[
 I(X,f)=\sum_i z_i I(X,v_i).
\]
This includes the case of an empty sum and hence vanishing on a
fibre. The label stays fixed throughout.

For two presentations `h` and `k` of the same function by `LeviPeak.Cut`,
the compact representatives at \(X\) agree on this fibre because the
two cutoffs have value one at \(X\). Thus the functions `height` agree
everywhere and so do their Fourier transforms `frequency`. This equality
does not assert the integrability of either function.
