# Rational points in an adelic class

`Langlands.Stabilization.Elliptic.RationalImageStatement` concerns an affine
group scheme $G$ locally of finite type over a number field $F$. In particular
$G$ is of finite type. Write $\mathbb A$ for the adèles of $F$,
$k=\overline F$ and $B=\mathbb A\otimes_F k$.

The first assertion is injectivity of `fromClosure`, the change of scalars
on conjugacy classes from $G(k)$ to $G(B)$. The second concerns a single
class $z$ of $G(k)$. `AdelicClasses F G z` contains the classes $a$ of
$G(\mathbb A)$ with the same image in the classes of $G(B)$ as $z$.
For each such $a$, the statement gives
$$
a\in\operatorname{im}(\mathrm{localize}_z)
\quad\Longleftrightarrow\quad
\exists x\in G(F),\quad [x_{\mathbb A}]=a.
$$
Here the domain of localization consists of rational conjugacy classes
whose image over $k$ equals $z$. The right side only asks for a rational
point in the adelic class. In Lean the point is a section of $G$ and
`extendSection` evaluates it over the adèles.

## Origin and scope

This statement isolates a change of index implicit in R. E. Kottwitz,
*Stable trace formula: elliptic singular terms* (1986), §6, Theorem 6.6,
and §9, pp. 394–395, especially (9.6.2)–(9.6.4). The theorem tests
whether an adelic class meets the rational points. The counting argument
uses fibres of localization within one geometric class. The statement here
relates those two conditions using the indices from
`Langlands.Stabilization.Elliptic.AdelicFibre`. It makes no assertion
about an obstruction character or the number of rational lifts.

To see the role of finite type, consider the transporter between two
$k$-points under conjugation. It is a closed subscheme of $G_k$ since
$G_k$ is separated, and hence of finite type over $k$. A $B$-point
makes it nonempty since $B$ is a nonzero algebra over $k$. The weak
Nullstellensatz then gives a $k$-point. This explains the injectivity
assertion. If a section $x$ realizes $a$, its two scalar extensions to
$B$ agree. Injectivity forces $[x_k]=z$, giving the required lift.
Conversely, any representative of a class in the localization fibre
realizes $a$. The Lean module states these results.
