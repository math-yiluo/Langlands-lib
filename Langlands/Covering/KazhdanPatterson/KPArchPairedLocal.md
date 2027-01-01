# Joint convolution normalization at one complex place

`PairedLocalStatement` compares the ordinary and covering families on the same
local extension at a complex place. Fix Haar measures on the extension and on
$\mathrm{GL}_r(\mathbb C)$. There is a positive scale $a$ independent of the
radius $R$ and the positive real multiplier $d$. Pulling `linearPower` back by
the projection gives a scaled power family of scale $a$. Multiplying
`coverPower` by $d$ gives one of scale $d n^r a$.

This is an internal consequence of `exists_power_scale` and the complex test
formulas. In `pairedLocal`, apply `exists_power_scale` once to the proper
surjective map `project`. Its conclusion is uniform in the twisting character.
Use the trivial character for the radial source and the phase character for
the radial target. Properness gives compact support on the source side, and
`compact_coverTest` gives it on the target side. The two self-adjointness
lemmas in `KPArchComplexSmoothing` apply at index zero. The inverse dilation
raised to the power $j$ in the formula for `coverPower` contributes $n^r$ to
the scale. Finally `IsScaledPowerFamily.rescale` contributes $d$.
