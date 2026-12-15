# Levi inflation and the full nilradical

For a theta-stable parabolic $\mathfrak q$ with real Levi $L$, `projectionMap` is a map of pairs from $(\mathfrak q,L\cap K)$ to the Harish-Chandra pair of $L$. Its group map is the identity and its Lie algebra map is the Levi projection. Equivariance follows from the defining compatibility of the projection with conjugation.

To see that this map is geometric, first suppose $1\otimes X$ belongs to $\mathfrak q$ for $X$ real. The grading element is purely imaginary, so complex conjugation puts the same vector in the opposite parabolic. Its bracket with the grading element is in the positive part of the grading and also in the nonpositive part, hence vanishes. The centralizer description of the Levi puts $X$ in the real Levi Lie algebra. For a tangent curve this makes the derivative in the ambient algebra a Levi derivative, and the projection is the identity on the included Levi algebra. Thus `inflate` gives a parabolic pair module by restriction.

`nilModule` supplies the finite-dimensional module needed to twist this inflation by the determinant. On the full nilradical the compact action is the restriction of conjugation and the Lie algebra action is by brackets. Extending each functional first to the parabolic and then to the ambient algebra gives continuity and the required tangent derivative from the ambient adjoint action.
