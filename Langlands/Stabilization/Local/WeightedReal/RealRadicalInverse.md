# Inverting the real radical substitution

Arthur, *The local behaviour of weighted orbital integrals*, p. 255, (6.6),
uses the radical variable in the induced integral. With an extra weight on
the conjugating element one needs to recover that element's radical factor.
`RealRadicalInverseStatement` gives the inverse in the real twisted chart
when the differential of the inverse adjoint action on the radical has no
fixed vector. Here $y$ is the initial Levi point, $v=x^{-1}y\tau(x)$,
$i$ and $j$ are the radical and Levi embeddings, and $z$ is the origin.

For each such $v$, $u\mapsto N(v,u)$ is a bijection satisfying
$$
i(N(v,u))^{-1}j(v)z\theta(i(N(v,u))) = j(v)i(u)z.
$$
The same Borel function works for all the conjugates and takes the value
one off the orbit. Writing $A$ for the radical action of $j(y)z\theta$ and
$B$ for that of $z\theta$, the Haar measure $du$ is the pushforward by
$N(v,\cdot)$ multiplied by the positive scalar
$|\det(1-dA^{-1})|^{-1}|\det(dB)|^{-1}$. The second factor reflects the
placement of the radical variable before the origin. This is a derived
change of variables for a fixed $y$ and does not assert measurability in $y$.
