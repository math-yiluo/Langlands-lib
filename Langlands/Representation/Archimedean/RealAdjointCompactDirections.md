# Compact directions for adjoint invariant values

`adjointCompactDirections L` consists of unit vectors in the derived ideal
whose images under every single real adjoint exponential have norm at least
one half. We use the finite basis norm. The derived ideal is closed and the
norm inequalities are closed conditions, so this is a compact subset of the
unit sphere.

For a Lie algebra with central radical, none of these vectors can be adjoint
nilpotent. Indeed nilpotence passes to the derived ideal, where the Killing
form is nondegenerate. A Jacobson–Morozov triple gives a direction acting on
the vector by the scalar two. Exponentiating for time $\log(1/4)/2$ would
reduce the norm to one quarter.

## Preserving an invariant value

`IsRealAdjointFlowInvariant f` requires the real function $f$ to be unchanged
by all adjoint exponentials. This implies invariance under the finite products
used in adjoint slice charts. No continuity of $f$ is required.

For a central vector $z$ and a nonzero regular derived vector $x$, consider
all derived vectors $v$ with the same discriminant as $x$ and with
$f(z+v)=f(z+x)$. This set contains $x$ and is stable under each adjoint
exponential. The discriminant at zero vanishes, since otherwise the regular
kernel dimension formula applied at zero and at $x$ would force $x$ to be
central. Continuity of the discriminant therefore bounds the norms in this
set away from zero.

Choose $v$ of norm less than twice the infimum of those norms. Then
$y=v/\|v\|$ lies in `adjointCompactDirections L`. Taking $t=\|v\|$ gives
$0<t\le 2\|x\|$ while preserving the discriminant and the invariant value
at the central translate. This supplies compact directions for passing from
local bounds near individual nonnilpotent directions to a uniform estimate.
