# The local profile of the identity in $\mathrm{SU}(3,1)$

`unitaryProfile` proves [UnitaryProfileStatement](UnitaryDescent.md) for the
rational unitary chart. The count specializes the rational return argument
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.8.4, pp. 920–921, (4)–(5). The separate hypothesis on relevance models
VII.5.5(4), p. 822 (`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).

## A lift of the base tuple

Use `Chart.places` with the prescribed levels $U_v$. Write $b$ for the
identity transporter. By [descentDoubleClasses](DescentDoubleClassesProof.md)
the image of the invariant map is the kernel of the map to ambient
cohomology, so the invariant of $b$ lies in this kernel. At every place
the homomorphism on geometric points sends $b$ to the local identity $b_v$.
By [descentSelection](DescentSelectionProof.md), localization of the global
invariant gives the invariant of that same $b_v$.

Take any finite $V$ containing the finite set of places with $1\notin U_v$.
For $v\notin V$ the endpoint of $b_v$ is $1^{-1}\theta_v(1)=1\in U_v$.
Thus $b_v$ belongs to `K v` and witnesses that the localized invariant
belongs to the image of `K v`. The local membership criterion of
`descentSelection` gives $b\in\mathrm{outside}(V)$. Its profile on $V$
then places it in the fibre of the base tuple.

## One returning representative

Let $G$ be the geometric ambient group, $N$ the image of the geometric
stable centralizer, and $R$ any given family satisfying `Represents`.
To restrict $R$ to a profile, `DescentPlaces.Represents.bijOn_fibre` uses
[descentRepresentatives](DescentRepresentativesProof.md) with the left
action on $G/N$. The identity coset $\eta$ has stabilizer $N$, so the
required index is one. For each $y\in\mathrm{outside}(V)$, surjectivity on
double classes gives $z\in R$ with $z=ayg$, where $a\in N$ and $g$ is
Galois fixed. Since $a^{-1}$ fixes $\eta$,
\[
  g\cdot(z^{-1}\cdot\eta)=y^{-1}\cdot\eta.
\]
Thus $R$ itself gives the finite orbit cover. The restriction clause now
gives a bijection from the representatives having the base profile to the
double classes in the base fibre.

In particular, some $y\in R$ has that profile and the double class of $b$.
It belongs to the fibre since $R\subseteq\mathrm{outside}(V)$. In this
chart `Chart.geomStable_eq_full` identifies $N$ with the full geometric
centralizer. Hence [Chart.returns_iff_doubleClass](UnitaryRationalFibreProof.md)
for `Chart.inclusion` identifies rational return exactly with equality to
the double class of $b$. The chosen $y$ returns, and injectivity on $R$
makes any other returning representative equal to it. The count allows
other rational classes in the same local fibre.

## Relevance

Global relevance restricts to the tests at $V$. Conversely, suppose those
tests hold. At each $v\notin V$, apply `GoodAway` to the localized identity
in `K v` exhibited above. This gives the remaining tests for global relevance
independently of the existence of a representative family.
