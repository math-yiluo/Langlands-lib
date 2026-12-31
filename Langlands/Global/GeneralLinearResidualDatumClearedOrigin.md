# The value at zero after clearing a possible simple pole

`HasClearedSwap` is a pointwise condition on the actual block permutation
integral. For each adelic argument $p$, write $t=x_i-x_j$. It asks for
a scalar function $R$ analytic at every point of the closed right
half-plane, agreeing with $(t-1)M((i\,j),x)v(p)$ for sufficiently
large $\operatorname{Re}t$, and satisfying $R(0)=v(p)$.

For $i<j$, `HasClearedSwap.neg` compares this scalar function with any
`HasSlotExpansion` at zero. Evaluation at $p$ gives a meromorphic
function $H$ in block coordinates. A separated centre deep enough
in the chamber satisfies both the regularity threshold of the
expansion and the gap threshold of $R$. Both inequalities persist
on an open neighborhood, where $R(t)=(t-1)H(x)$.

The preimage under the gap of the domain of analyticity of $R$ contains
the convex set $\operatorname{Re}t\geq 0$. Hence the selected centre
and zero lie in the same connected component. The local denominator
identity theorem extends the equality to zero, where the coefficients
of the expansion are holomorphic. This gives $v(p)=-H(0)$.

`hasOriginSign_of_cleared` obtains an expansion at zero from the Weyl
image for a contour with a coroot chart. The equal ranks needed for
the transposition follow from the common cuspidal class. The result
requires the cleared value condition on all such sections.
