# Transferring ordinary determinant twists

An `IsAutomorphicTwist` is a continuous unitary character $\omega$ of
the adelic group, trivial on rational points and on the images of adelic
unipotent groups. Write $T_\omega$ for `characterMultiple`, pointwise
multiplication by $\omega$. This preserves pointwise norms and takes
compactly supported continuous tests to such tests.

For the ordinary Borel, `BorelDeterminantType.exists_twist` expresses a
section of determinant type as $T_\omega v$ with $v$ of trivial normalized
inducing character. The character is the pullback of the idèle character by
`ordinaryDeterminant`. Continuity and triviality on rational points follow
from `determinant_character_properties`, and the determinant is one on
unipotent images. Multiplying the section by the inverse character cancels
precisely the inducing character, leaving the half-modulus factor.

For induced convolution $I$ and the intertwining operator $M$ from a
parabolic to itself the identities are
$$
 I(\lambda,f) T_\omega v = T_\omega I(\lambda,T_\omega f)v,
 \qquad M(w,\lambda)T_\omega v=T_\omega M(w,\lambda)v.
$$
The first follows from $\omega(gy)=\omega(g)\omega(y)$ in the convolution
integral. For the second, the character on $w^{-1}ug$ is $\omega(g)$,
since the Weyl representative is rational and $u$ lies in the unipotent
image. The normalizing height factor commutes with this multiplication.
The identities use the defining integrals, with the measure-theoretic
convention of zero for a nonintegrable function. They make no assertion
about continued operators outside the domain of convergence.
