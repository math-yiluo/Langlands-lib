# Square integrability for scalar linear equations on a ray

Consider a differentiable complex-valued function \(w\) satisfying
\(w'=\lambda w+g\) with continuous square-integrable forcing \(g\) on
\((1,\infty)\). Assume that \(\operatorname{Re}\lambda\ne0\) and that for
every \(\eta>0\) there are arbitrarily large \(t\) with
\(\lvert w(t)\rvert\le e^{\eta t}\).

The derivative of the squared norm equals
\(2\operatorname{Re}\lambda\,|w|^2+2\operatorname{Re}(\overline{w}g)\).
The cross term is bounded in absolute value by
\(\beta|w|^2+\beta^{-1}|g|^2\) for any \(\beta>0\).
When the real part is negative, integration on \([1,T]\) bounds the
squared norm integral in terms of the initial value and the forcing.

When the real part is positive, `exponentialDamp` multiplies \(w\) by
\(e^{-\eta t}\) with \(\eta\le\operatorname{Re}\lambda/2\).
The damped equation still has positive real part, and the forcing norm
decreases on the ray. Integrate up to an endpoint \(B\ge T\) at which the
damped norm is at most one. For each \(T\) one may also require
\(\eta T\le1\), so the squared norm of \(w\) on \([1,T]\) is bounded by
\(e^2\) times the squared damped norm there. The bound is uniform in \(T\).
In both cases the bounded integrals over growing intervals imply
square integrability on the ray.
