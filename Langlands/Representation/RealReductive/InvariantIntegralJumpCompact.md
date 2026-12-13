# Compactly supported jump formula in exponential charts

`Jump.compactLimits` assumes `RankOneOrbitalProfileStatement` and the
local formulas for two functions obtained from a common test on the
rank-one model. These hypotheses isolate the analytic calculation for
compactly supported tests in the jump relation of Knapp, *Representation
Theory of Semisimple Groups* (1986), §XI.3, (11.36), printed p. 398,
and §XI.4, item (3), printed pp. 402–403.

Use the common domain `E × ℝ`, with `E = 𝔥 ∩ ⁰𝔤`. In lifted exponential
coordinates about `x,x'` pull back the original function by
`(Y,t) ↦ Y − a(Y)T + tT` and the split function by
`(Y,t) ↦ κY + tV`. Here `V` denotes the vector in the split Cartan.
The split function is multiplied by the relative constant `c`.

For a word of length `k`, choose the profiles of order `k`. The split
function is smooth at the origin of its chart, so `paired_of_profiles`
applies even though the integral formulas exclude the wall.

The linear maps send `(z,a(z))` to `z` in the first chart and `(z,0)`,
`(0,1)` to `κz`, `V` in the second. `pullLine` proves the derivative
transport directly from addition in the lifted exponential. The split
operator is `Jump.twist`, the sum of the derivative along `κz` and
`i a(z)` times the derivative along `V`. Constant multiplication commutes
with the real line derivative. Induction on the word, with an arbitrary
remaining order, now applies `Paired.step` once per letter. At order zero
`Paired.limits` gives the two one-sided limits and their difference,
which is `c` times the transformed word at `x'`.
