# Local linear powers in degree two

`KPArchRadial.doubleLinearPower` uses the degree-two radial source at each
infinite place. At complex places the test is `ComplexPlace.linearPower`.
At real places `realLinearPower` takes the convolution power of `realSource`
on the real matrix group and evaluates it in the coordinates `realLinearModel`.
Both conventions give $j+1$ factors at index $j$. The measures on the two
matrix groups can be arbitrary Haar measures.

`realLinearPower_extension` first extends the real source smoothly to all
real matrices by complexifying the entries. Inductively, the next extension
integrates the preceding extension evaluated at $y^{-1}X$ against the initial
test in $y$. Its support in the integration variable lies in a fixed compact
set, so `compactLinearParameterIntegral` gives smoothness. Evaluating the
infinite adele at the real place now gives the required smooth function.
Continuity and compact support follow by the coordinate homeomorphism.

Inversion invariance and reality of the initial real test give self-adjointness.
The pullback power law `exists_power_scale` accounts for the change of Haar
measure under the coordinate map. Together with the complex results this gives
`doubleLinearPower_input` and `doubleLinearPower_scaled`, in particular a
positive local scale independent of the radius.
