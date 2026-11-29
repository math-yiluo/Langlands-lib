# Local square-integral bounds for derivatives of smooth adelic functions

Let a smooth complex-valued function on the adelic points of a connected
reductive group be finite under the right archimedean part of a maximal
compact subgroup and under the archimedean enveloping center. For each word
of archimedean directions there are a compact set of right increments and a
constant such that the squared norm of the derivative at each point is at most
that constant times the integral of the squared norm of the function on the
corresponding right-increment set. The estimate applies to functions on
inducing quotients.

`exists_elliptic_functionInfiniteSlices` provides one elliptic equation for
all archimedean slices of the function. Translate each slice so that its
value at the identity is the value at the chosen evaluation point. Left
translation preserves the equation. The interior estimate bounds each
iterated derivative at the identity by the local square integral of the
translated slice. The finite open right level then bounds this archimedean
square integral by an adelic square integral on a fixed compact set.

This extends the argument of `adelicLocalL2DerivativeBound` to scalar-function
slices. Harish-Chandra uses ellipticity and compact and center finiteness
to obtain a smooth reproducing kernel in *Discrete series for semisimple
Lie groups II* (1966), §8, Theorem 1 and its proof, pp. 18–19.
The registered source is `harish-chandra-1966-discrete-series-ii`, SHA-256
`3ad72529bddbfe96e537bc3f49df6aa3223169c2abbe265d858c32c48545f3d9`.
The proof here obtains the derivative estimates directly from the interior
estimate for the common elliptic equation.
