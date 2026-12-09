# Local adjoint coordinates at a transverse slice

Let \(G\) be a finite-dimensional real Lie group and \(x\) an element
of its Lie algebra. Take a complement \(P\) to \(\ker\operatorname{ad}x\)
and a complement \(W\) to \(\operatorname{im}\operatorname{ad}x\).
In `adjointNormalSlice`, the parameter \(p\in P\) gives the product of
one-parameter subgroups in the direction \(-p\), using basis coordinates.
The map sends \((p,w)\) to the adjoint action of this product on \(x+w\).

Differentiating at \((0,0)\) gives \([x,p]+w\). The derivative is the
equivalence `adjointNormalTransverseEquiv`, and the inverse function theorem
supplies a smooth partial diffeomorphism near \((0,0)\).
When the Lie algebra has nondegenerate Killing form and \(x\) is
adjoint-nilpotent, the complement from `NilpotentNormalEuler` gives
a more precise description on a small product neighborhood. Adjoint
conjugacy preserves the nilpotence and rank of the adjoint operator.
Together with `NilpotentRankSlice`, this proves that the points in
the closed nilpotent rank bound at \(x\) are exactly those with \(w=0\)
in these coordinates.

This gives the local orbit and transverse coordinates used for nilpotent
support in Nolan R. Wallach, *Real Reductive Groups I*, §§8.3.6–8.3.7.
