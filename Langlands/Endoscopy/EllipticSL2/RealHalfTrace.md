# Multipliers in the half-trace coordinate

The first coordinate in `matrixCoords` is $\operatorname{tr}(g)/2$.
For any smooth complex function $\varphi$ on the real line,
`halfTraceMul` multiplies a group test by
$\varphi(\operatorname{tr}(g)/2)$. The original test supplies compact
support. Composing $\varphi$ with the coordinate projection and
multiplying by an ambient smooth extension gives smoothness.

This construction is the real counterpart of the trace multiplication
in `NonarchimedeanImage`. The half-trace agrees with the real coordinate
on the elliptic torus, and with $x$ throughout either Jordan sheet over
$x=\pm1$. The formula `Cone.coords` lets the multiplier pass through the
integral defining `Cone.form`, hence through every `JordanMeasure.orbit`
by `JordanMeasure.orbit_eq`. For `testTransfer_halfTraceMul` the central
formula follows by taking the signed difference. At a regular point, each
conjugate of either representative has the trace of the embedded point.
The same scalar can therefore be taken out of each group integral.
`testTransfer_eq_of_re_eq` uses `torusTrace_eq_iff` and inversion
invariance to show that all these transfers depend only on the real
coordinate.

For nonsquare real radicand and Haar measures on the group and torus,
`exists_halfTrace_separator` produces a group test with normalized real
transfer one at a given regular point, zero at all distinct half-traces
in a prescribed finite set, and zero on **each** measured Jordan orbit.
The constant torus test one has a preimage by `mem_range_realTransfer`.
Multiply that preimage by a smooth bump equal to one at the chosen
half-trace and vanishing at the other specified values and at $\pm1$.
The norm equation and regularity ensure the chosen value avoids both
central half-traces.
