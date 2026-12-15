# Comparing the induced character with the adjacent limits

Work in a connected group with a theta-stable Cartan, a real root $\alpha$
and a compact inverse Cayley Cartan. Take a parabolic whose split part is
the split part of the Cartan. Write $H$ for the coroot, $b$ for a rank-one
wall point, and $z\in\ker\alpha$. The definitions `wallCartanPoint` and
`wallZeroLeviPoint` place $b\exp X$ in the Cartan subgroup and
$m(z)=b\exp z$ in the norm-one Levi, respectively.

Indeed, a compact logarithm of $b$ exists by `exists_wallLogarithm`.
The common tangent $z$ lies in the compact Cartan as well. Hence $m(z)$
lies in the compact part of the original Cartan, which lies in the
norm-one Levi by `cartanCompactPart_mem_zeroLeviSubgroup`. If $u,n$
are the tangent and integral normal coordinates of the logarithm, then
`wallZeroLeviPoint_eq` writes $m(z)$ as $\exp(T(u+z))$ times the $n$th
power of the coroot sign. Here $T$ embeds the common tangent into the
compact Cartan. Its Cartan subgroup fixes the compact normal under the
adjoint action, so $m(z)$ commutes with the reflection representative.

For basic data at exponent zero, assume regular character functions for
the inducing and induced representations and the indicated central action
on the induced space. On connected real points `inducedCharacter_wall`
gives, for all sufficiently small $z$ and all $t>0$,

$$
 |D_G(x)|^{1/2}\Theta(x) = 2 |D_M(m(z))|^{1/2}\Theta_\delta(m(z)),
 \qquad x=m(z)\exp(tH).
$$

The split tube regularity theorem supplies a single neighborhood for all
positive heights. The two exponentials in `inducedCartanCharacter_coroot`
are both one.

Suppose further that the adjacent chambers $S\cup\{\beta\}$ and
$S\cup\{-\beta\}$ give limits with the same parameter and local regular
trace densities $\Theta_1,\Theta_2$. With the finiteness and topology
hypotheses of `adjacentLimitWall_kernel`, `inducedCharacter_eq_adjacent_iff`
identifies $\Theta(x)=\Theta_1(x)+\Theta_2(x)$ pointwise on a possibly
smaller tube with the condition

$$
 |D_M(m(z))|^{1/2}\Theta_\delta(m(z))=
 -(-1)^q(-1)^{|P|}\epsilon^n K(u+z).
$$

Here $q$ is half the difference of the dimensions of the noncompact
space and split center, with natural number division, $P$ is
`wallPairedRoots`, $\epsilon$ is `wallResidualSign`, and $K$ is
`wallKernelSum`. This follows by cancellation of the nonzero ambient
discriminant factor and of two. The equivalence leaves the verification
of the norm-one Levi formula as a separate problem.
