# The discriminant in the radical substitution

The substitution after (6.2) in Arthur, *The local behaviour of weighted
orbital integrals*, pp. 251–252, pairs a group Jacobian with the discriminant
in the connected centralizer. The two assertions in `RadicalNormalizationStatement`
separate the linear calculation from the integral. They concern one radical,
with its opposite identified with the dual using an invariant pairing.

## Linear calculation

Write $V$ for the radical space and $T$ for the **inverse** action of the
central parameter on $V$. Suppose $1-T$ is invertible and $U$ commutes with
$T$, with $U-1$ nilpotent. `OppositeDeterminantStatement` asserts
$$
\det(1-UT)=\det(1-T).
$$
Indeed, after factoring off $1-T$, the remaining operator is the identity
minus a nilpotent operator. Suppose also that $\sigma$ is carried by a linear
isomorphism to the action $1\oplus T^{-1}\oplus T^*$ on $L\oplus V\oplus V^*$,
where $T^*$ denotes the transpose. Its fixed subspace corresponds to $L$.
The product of the determinants on the two moving summands is
$(-1)^{\dim V}\det(T^{-1})\det(1-T)^2$. Over a nonarchimedean local field
this gives the second assertion of the linear calculation,
$$
D(\sigma)^{1/2}=|\det T^{-1}|_F^{1/2}\,|\det(1-UT)|_F.
$$
Here $D(\sigma)^{1/2}$ means `twistedDiscriminantFactor`, computed on the
quotient by the fixed subspace.

## Group integral

For the rational dynamic Levi and radical of `RadicalChange`, take commuting
Levi points $a,\xi$ with inverse actions $T,U$ on the radical Lie algebra.
The nilpotence and invertibility conditions above and the indicated splitting
of $\operatorname{Ad}(a)$ on the whole Lie algebra are explicit hypotheses.
Let $c_{a\xi}(n)=(a\xi)^{-1}n^{-1}a\xi n$. If $g$ is integrable for Haar
measure $du$ on the radical and $f(n)=g(c_{a\xi}(n))$ almost everywhere,
`RadicalIntegralStatement` asserts integrability of $f$ and
$$
D(\operatorname{Ad}(a))^{1/2}\int f\,du
=|\det T^{-1}|_F^{1/2}\int g\,du.
$$
This is the contribution from the radical to the passage from (6.2) to
(6.4). The formula retains the square root of the modulus. The identification
of the weighted integrands under substitution is a separate input. The
statement does not assert the global decomposition or the limit of the
weighted orbital integral of Mœglin–Waldspurger I, II.1.5.
