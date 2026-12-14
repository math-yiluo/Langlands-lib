# Integral conjugators for closed adelic orbits

`Langlands.BaseChange.Unitary.SimilitudeLevelCosets` concerns an arbitrary tensor level for an affine group scheme of finite type over a number field. Outside finitely many places every component of every point in a fixed compact adelic set lies in the local level.

Suppose the adelic twisted orbit of $y$ under a scheme automorphism is closed. Then at almost every finite place $v$, the component $y_v$ belongs to the level $U_v$. Moreover, if $x^{-1}y_v\theta_v(x)$ belongs to $U_v$, then $x$ is a product of an element of the twisted centralizer of $y_v$ and an element of $U_v$.

The second conclusion is the condition `IsTwistedCosetCondition` used in `Langlands.TraceFormula.UnitTwistedOrbitalCoset`. It follows from the compactness of the product level and the closed embedding of the quotient by the twisted centralizer into the adelic group. The formulation does not require the twist to preserve the level.
