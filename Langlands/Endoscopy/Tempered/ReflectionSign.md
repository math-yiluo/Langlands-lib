# Comparing the two reflection signs

The theorem `reflectionSign` proves `ReflectionSignStatement`: at a good
GL place $j$ of width $n$, the determinant sign of the reflection generator
on the component quotient is $(-1)^n$, and the character $\chi$ that is $1$
on the identity component and $-1$ off it takes this value at the chosen
lift $g$ of the reflection.

## The sign on the component quotient

`reflectionSign` evaluates the component map with `componentHom_refl_good`.
The image of the reflection generator is the class of the coordinate vector
`Packet.e k`, where $k$ is the inserted place of $j$ with Boolean index
`false` in `q.places`. The descended determinant `evenDet` on this class is
the determinant functional `GoodFamily.det` on the coordinate vector, which
is the dimension at $k$ modulo two. By `inserts` the block at $k$ is the GL
block of $j$, so this dimension is $n$. Evaluating `parityCharacter` and
applying `parityCharacter_natCast` yields $(-1)^n$.

## The flip count of the signed permutation

In `ReflectionSign.width_parity` the block sign of the correspondence is
supported on a single block of width $n$ with value $1$, so the sum defining
`BlockMap.parity` reduces to $n$ modulo two. The two allowed bounds on the
cuts, $m$ and $m+1$, are handled by `Even.Chart.block_parity` and
`Even.Chart.parity_succ` respectively. Both give the flip count modulo two
as the block parity plus the residual bit, which is zero. In the turned case
the correspondence is for the conjugate of $s$ by the last-axis reflection;
`flips_comp_parity` adds the flip count of that reflection twice, so it
cancels in $\mathbf Z/2$ and the flip count of $s$ is again $n$ modulo two.

## Membership in the special orthogonal subgroup

`ReflectionSign.in_special` writes $U$ for the splitting matrix and $X$ for
the point after extending scalars. The frame reading gives $U^{-1}XU=N(s)$
as an equality of units by `Even.Chart.mono_val`. Multiplying on the left by
$U$ puts this in the form $XU=UN(s)$ used by `Even.Chart.mem_of_read`, which
identifies membership in the special orthogonal subgroup with even flip
count. Equality of underlying matrices identifies its witness with the
original point.

## The character of the lift

The group chart transports this test to membership of $yg$, or of
$yg^{-1}$, in the identity component. Left multiplication by the element $y$
of the identity component, and in the second reading inversion, preserve
membership in that subgroup, so $g$ lies in the identity component exactly
when $n$ is even. Evaluating $\chi$ by its defining hypothesis and comparing
with $\delta = $ `parityCharacter` $n$ in the two cases of the parity of $n$
gives $\chi(g)=\delta$.
