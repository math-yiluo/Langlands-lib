# Relative cochains on the tangent quotient

Let \(P\) be a compatible Harish-Chandra pair with compact group \(K\), complex
Lie algebra \(L\), and compact Lie subalgebra \(\mathfrak k\). The definition
`tangentAction` is the action of \(K\) on \(L/\mathfrak k\) induced by the
adjoint action of the pair. The definition `tangentExteriorAction` gives the
induced action on its \(q\)-th exterior power.

Suppose \(L\) is finite-dimensional and the coefficient group action
has, after applying each algebraic linear functional, the prescribed
coefficient Lie algebra derivative along each tangent curve of \(P\) at zero.
The theorem `equivariantCochain_apply_lie` derives \(\mathfrak k\)-equivariance
of a \(K\)-equivariant alternating cochain. After applying a functional to the
cochain, the proof writes it in basis coordinates as a continuous multilinear
map. The derivative formula for that map gives the sum of the derivatives in
each slot. Compatibility then extends the identity from tangent directions to
their complex span.

The equivalence `cochainsEquivTangentIntertwiners` identifies the degree-\(q\)
relative cochains with \(K\)-intertwiners from \(\bigwedge^q(L/\mathfrak k)\) to the
coefficient representation. A relative cochain vanishes whenever any slot
lies in \(\mathfrak k\). To descend the cochain, the proof chooses a linear
section of the quotient map. Replacing the inputs by their lifts via this
section changes each slot by an element of \(\mathfrak k\), so multilinearity
and horizontality give the original value. The resulting map on the exterior
power intertwines the \(K\)-actions by equivariance of the quotient map and the
original cochain. Pullback along the quotient gives the inverse, using
`equivariantCochain_apply_lie` to verify its compact Lie algebra condition.

This is the tangent-quotient description of relative cochains derived from
the Library's horizontal alternating cochain model in `HarishChandraPair`.
The weak derivative hypothesis uses the compatibility conventions of that
model.
