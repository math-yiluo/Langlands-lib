# Neutral reduction in a tame splitting field

Let $L$ be a finite extension of $K((t))$ with tame Laurent coordinates
`c` and a generator $\sigma$ acting on the parameter by multiplication by
$\zeta$. Suppose $I$ acts on the finitely generated character group $X$
through powers of the action of $g\in I$. Write $s=\rho(g)$. The points
in question are characters $p:X\to L^\times$ satisfying
$p(sx)=\sigma(p(x))$.

`TameNeutralReductionStatement` gives three comparisons.

1. Every character value has order zero if and only if the whole character
   has a unique lift to the units of the integral closure of $K[[t]]$ in $L$.
2. The reduction of any such lift is inertia-fixed.
3. The condition `tameNeutral` is equivalent to having such a lift whose
   reduction lies in the identity component of the fixed torus, computed
   on the spectrum of the group algebra of $X_I$.

This internal comparison relates the kernel description in
`TameQuotientStatement` to the geometric criterion in
`FixedTorusComponentsStatement`. It uses the compatibility of the leading
coefficient with rotation and the equality of the subgroup of inertia
differences with the image of $s-1$. The assertion is in the coordinates
of a splitting field. Identifying the integral points of a particular
smooth group scheme requires a separate comparison with that scheme.
