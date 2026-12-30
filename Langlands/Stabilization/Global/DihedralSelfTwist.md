# The determinant sign and the real reflection

`DihedralSelfTwistStatement` gives a sufficient condition for the exchange
of local operators in `DihedralReflectionStatement`. It applies to the
comparison of Arthur, *The Endoscopic Classification of Representations*,
§3.3, p. 143, (3.3.9)–(3.3.10), with Labesse and Langlands,
*L-indistinguishability for SL(2)*, pp. 762, 766 and 773–775. The sign
convention is the local difference on p. 762 and its product on p. 766.
For determinant subgroup $\{1\}$ and index one, the type (a) weight of
Proposition 6.7 is the indicator that the product is $+1$. The operator
criterion below is an internal deduction.

Choose one place $v$ of a product in `Dihedral.PacketTest` and a topological
group isomorphism $\alpha$ from the local group to $\mathrm{SL}_2(\mathbb R)$.
Write $V_b$ for the local spaces at $v$, $s_b$ for their signs and $D$ for
the diagonal operator with entries $s_b$. In `RealSelfTwist` the signs
are distinct and there is an action $\rho$ of $\mathrm{GL}_2(\mathbb R)$ by
continuous linear maps on $\prod_b V_b$. On $\alpha(x)$ it acts by the
given $\pi_b(x)$ on each component. For $\det g<0$ it satisfies
$$
\rho(g)D=-D\rho(g).
$$
Only the operators are required to be continuous for this general linear
action. These are assumptions on a model of the restriction. The statement
does not identify a packet or assert the existence of this model for a
particular parameter.

There is an involutive permutation $\tau$ of the labels reversing the signs.
The map `relabel` applying it at $v$ is an involution on tuples. Each tuple
and its image have opposite product signs and their type (a) weights add
to one. For any local test $q$ obtained by pulling back the original test
at $v$ by conjugation by $\operatorname{diag}(-1,1)$ in the $\alpha$
coordinates, `ExchangesSigns` holds and
$$
 \operatorname{Tr}_{a}(f[v\gets q])=\operatorname{Tr}_{\mathrm{relabel}(a)}(f),
$$
where $\operatorname{Tr}$ denotes the product of local traces. Both test
operators at $v$ use the same Haar measure from the local action. The
assertion about $q$ requires that the pullback belong to the given test
space. It makes no assumption about endoscopic character values.
