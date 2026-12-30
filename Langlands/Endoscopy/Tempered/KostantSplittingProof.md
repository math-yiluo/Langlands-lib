# Computing the inverse splitting class

`Langlands.Endoscopy.Tempered.kostantSplitting` proves
[`KostantSplittingStatement`](KostantSplittingStatement.md). Let $S$ be
the given Lie splitting at $Y$, write $e$ for its equivariant identification
of the stabilizer with $T(K)$ and put $g=S.g$. Thus $g$ carries $Y$ to
the Cartan representative $Z$ in the given chart.

Apply [`Weighted.kostantNormalization`](../Weighted/KostantNormalizationProof.md)
with these torus coordinates and the given principal expansion and root
maps. It gives a pinned cocycle $m$ and the ordinary-class calculation
for every element carrying $Z$ to $Y$. For each $\sigma$, its pinned
correction property supplies a Weyl translate and a reduced word for it.
Use the same word in the assumed formula for the splitting. Injectivity
of the group chart then gives
$$
m_\sigma=g(r_\sigma n_\sigma)g^{-1}.
$$

Take $g^{-1}$ as the element carrying $Z$ to $Y$. By the base case of
`kostantNormalization`, a class is neutral exactly when it satisfies
`HasOrdinaryClass` for the pair $(g^{-1},g)$. Substitution for $m_\sigma$
reduces the required stabilizer coordinate to
$$
\begin{aligned}
g^{-1}\bigl(g\,\sigma(g)^{-1}m_\sigma^{-1}\bigr)g
 &= \sigma(g)^{-1}g(r_\sigma n_\sigma)^{-1} \\
 &= \bigl((r_\sigma n_\sigma)(g^{-1}\sigma(g))\bigr)^{-1}.
\end{aligned}
$$
This is the inverse of `S.raw` at $\sigma$. Since `S.inverse` is its
image under $e$, the locally constant cocycle `S.inverse` witnesses
`HasOrdinaryClass` for its own class. That class is therefore neutral.

A Galois-fixed $b$ is a transporter with $b^{-1}\sigma(b)=1$. By
`LieOrbitFactor.factor_smul`, the factor at $b\cdot Y$ is $L$ times the
character values on the inverse splitting class and the transporter
class. Both values equal one. Finally, when $L$ is the linear root
product and $d_h=a_h$ at every index, each active character is evaluated
at $d_h/a_h=1$ since $a_h$ is a unit. Inactive terms already equal one,
so the factor is one throughout this rational orbit.
