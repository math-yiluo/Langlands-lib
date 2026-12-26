# The auxiliary torus identity

`Langlands.Endoscopy.Cover.auxiliaryTorus` proves the [auxiliary torus
comparison](AuxiliaryTorus.md). It implements the character pullback used
in Kaletha, *Covers of reductive groups and functoriality*, §4.5, pp. 67–68.

`pull_value` transports both witnesses of `HasWeilValue`. Apply `boundedPull`
to the bounded pair and `ordinaryPull` to the ordinary cocycle. The new label
is `adjointCocycle` of the old one. The character value is preserved by the
evaluation clause of `TorusFunctorStatement`.

Choose a bounded lift $u_0$ of $t_x$ on the original torus and let $\nu$ be
its genuine character on $X$ from `RelativeCharacterStatement`. The quotient
$z_1=u_1/f^*u_0$ is an ordinary cocycle since the two labels agree. Form the
continuous genuine character on $X\times_S S_1$ given by
$$\mu(b,s_1)=\nu(b)J(z_1)(s_1).$$
The transported evaluation of $u_0$ times the ordinary evaluation of $z_1$
gives the evaluation of $u_1$, by the ordinary and product clauses of
`WeilEvaluationStatement` for $S_1$ (`corrected_value`). Its uniqueness of
values implies equality of all characters with this parameter on the image of
the pseudo-universal cover of $S_1$. Exactness and genuineness extend equality
to every lift (`character_unique`). In particular, $\mu$ is independent of the
bounded lift used in the construction.

Apply `RelativeCharacterStatement` to $r,u_0,k$ on $S$, obtaining $z_0=k u_0/r$.
Set $z=f^*z_0\cdot z_1$. The two occurrences of $f^*u_0$ cancel. Naturality
gives $J(z)(s_1)=L(z_0)(d(s_1))J(z_1)(s_1)$. On the kernel of $d$ this is
$\mu(1,s_1)$. In general, multiplying the comparison on $S$ by $J(z_1)(s_1)$
gives the comparison for arbitrary compatible lifts on the auxiliary side.
