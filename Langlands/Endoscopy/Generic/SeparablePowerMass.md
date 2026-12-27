# Separable orbital masses in power coordinates

`Langlands.Endoscopy.Generic.SeparablePowerMassStatement` concerns a group
acting by matrix conjugation on a finite dimensional space over a
nonarchimedean local field $F$ of characteristic zero. The matrices are over
a finite normed extension $E$. Assume the embedding identifies the maps
$d_y$ with commutators by $i(y)$ and the chart with the exponential near
zero. The pairing $β$ is the nondegenerate restriction of the field trace
of the product trace. Fix an additive character $ψ$ as in
`UnitaryAdditiveCharacter`.

A continuous family $C_y$ has columns $u_j i(y)^{k_j}$ in the embedding.
Call it a frame at $y$ when it is injective and its image is exactly the
centralizer in the given space. Let $X$ represent an orbit term with
separable matrix characteristic polynomial, and suppose $C_X$ is a frame.
Then the determinant $D$ of $d_X$ modulo its kernel is nonzero, and some
positive real scalar gives `OrbitTerm.SelfDualMass` on the centralizer.

Take any such self-dual coefficient $v$ and any coefficient $a$ for the
same term with coordinate Haar measure $db$ in $C_X$. Suppose $x$ is in
the closure of $s^{2n}g^{-1}X$ for $n\ge 0$ and $g$ in the group, with
$s\in F^\times$. Require frames near $x$, commutator rank $\sum_j 2 k_j$
at $x$, and a compact open additive subgroup $L$ whose annihilator for
$ψβ(-,d_x -)$ is $L+\ker d_x$. With $dT$ the self-dual measure for $ψ,β$,
$$
q=\frac{dT(L)}{db(C_x^{-1}L)}\ne 0,\qquad
\frac{a}{q}=v\sqrt{|D|_F}.
$$
Here the absolute value is residue normalized. The two coefficients in
this identity may be complex in the Lean formulation.

This is a specialization of `SelfDualFrameStatement` and
`DiscriminantMassStatement`. Separability over the matrix field gives the
invertible quotient commutator, and homogeneity of the power columns gives
the required scaling. `FrameMassUniqueStatement` permits the use of a
previously chosen coordinate coefficient. This comparison concerns an
incident orbit with a matching lattice. It asserts neither incidence nor
existence of that lattice.
