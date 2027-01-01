# The compact Fourier tests for a clean puncture

`phaseUpper_of_clean` concerns a relative line with a coordinate over $k$ and
a translated coordinate over a finite étale extension $E$. Assume the original
complex $A$ has perverse degrees at most zero and satisfies `CleanAt` for the
translated zero section over the image of its critical support. Restrict to
the translated punctured line, tensor with a nontrivial Kummer line and extend
by zero. The result satisfies `PhaseUpper` for each additive character of $k$.

For a finite étale change of base, write $a$ for the induced map of total
spaces. The proof uses `le_lineShriek_of_critical` in the coordinate over
$k$. The finite set is the projection of the critical support of $a^*A$.
This contains the projected critical support after the extension and the
Fourier twist. Indeed, the twists are trivialized on finite étale covers,
extension introduces no new critical points, and integral pullback preserves
both the point-closure dimension and the vanishing of each stalk group.

At each remaining point `punctureBoundAt` uses `CleanAt.pullback` to get an
immersed smooth test scheme. It is smooth over $E$ by `smooth_cancel_etale`.
The pulled back phase is dualizable by the corresponding property of the
arithmetic Fourier kernel, and its trivializing cover pulls back as well.
The original upper bound survives integral pullback and restriction by an
immersion. `le_puncturedPush` now gives the required compact bound over that
test scheme. The monoidal and composition constraints of pullback identify
this calculation with the one required by `LineBoundAt`.
