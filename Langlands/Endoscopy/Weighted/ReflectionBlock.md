# Simultaneous rank-one adjustment at a reflection

For a single inverted restricted direction in the signed comparison for
Mœglin–Waldspurger I.6.3(13), the absolute coroots above that direction
can carry different parameters. `WeylCup.ReflectionBlock` uses a parameter
torus $P$ with twist $\theta$, coroot product $c$ and split root map $r$.
The reflection inverts $c$ and fixes the kernel of $r$. The differential
satisfies $r(\partial c(a))=(a/\theta a)^2$.

Suppose the word ratio is $c(t)$ and the point satisfies
$r(v)=\theta(t)/t$. The signed coroot is required to factor through
fixed parameters. Its inversion factor can therefore be absorbed into
$t$ without changing the equation for $v$. For a square root $a$ of the
resulting parameter, the boundary of $c(a)$ kills the corrected value at
the reflection and puts the shifted point into the kernel of $r$.
`norm_kernel` takes a square root of this point and divides it by the
section applied to its root values. This preserves the square and gives
a fixed norm witness. `adjusted_norm` uses the single-inversion formula
to complete this norm in the auxiliary coordinates. The argument assumes
square roots in the parameter, point and scalar groups.

`SignedAction.Words.blockPoint` uses the chamber-change formulas for a
pair of restricted sections with the given labels. It assumes a single
negative direction fixed as an index, trivial scalar action at the
reflection, and a parameter $t$ for the second transported word relative
to the first with $r(v)\theta(t)=t$. The ratio uses the inverse parameter.
The theorem combines the simultaneous adjustment with the change of
chamber and returns `ShiftedPointNorm` in the original coordinates.
The equivariance and ratio laws for the argument functions and regularity
of the corrected cochain and its boundary shifts are required.
