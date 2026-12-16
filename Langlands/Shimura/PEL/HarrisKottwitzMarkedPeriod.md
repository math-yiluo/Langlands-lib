# Period coordinates at the source of a marking

Suppose a rational crystalline frame $\eta$ is given for $B$ and $m:X\to B$ is a rational marking of its lattice. `CrystalFrame.orderPeriod` constructs the integral comparison of `HarrisKottwitzOrderPeriod` for an action on $X$ realizing the conjugate order action. The period endomorphism $u$ of $X$ is the conjugate of the original one. The hypotheses include a Witt basis for $X$ satisfying the period equation, a description of the fixed coefficient field, the prescribed dimension of $X$ and a rational polarization on $B$.

Write $U=(m^{-1})^*$ on rational Dieudonné modules. `markedDual` sends $x$ to $\eta(x)\circ U$. Functoriality intertwines Frobenius, so evaluation on Frobenius images proves the dual Frobenius equation. Iterating this equation and using the intertwining equation for $u$ gives the fixed dual condition by descent of the original frame. The coefficient embedding then gives the linear map `markedFixed`.

This map is injective by surjectivity of $U$ and injectivity of $\eta$. The fixed basis from the given period basis counts the dimension of the codomain. The height formula for the divisible group and the Harris dimension identity identify this with the dimension of the reference algebra after extension of scalars. Thus the map is bijective.

For the order identity, use the intertwining equation for the marking and the compatibility of integral pullback with extension of scalars. The lattice recovery in `lattice_spec` and the evaluation criterion `IntegralMarking.functional_iff` give the integral equivalence. The point of the resulting comparison is the given crystalline point.
