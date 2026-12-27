# A Borel form with standard vanishing subsystem

`DominantBorelFormStatement` is a reduction for the classical flag
argument in Ngô, *Le lemme fondamental pour les algèbres de Lie*, proof
of Proposition 3.7.1, pp. 46–47. It combines conjugation into a Borel
with the choice of chamber for the vanishing roots of a toral element.

Let $G$ be a split pinned affine group over an algebraically closed
field $k$ satisfying `GoodCharacteristic` for the pinned base.
For any $X\in\mathfrak g(k)$ one can choose $v\in G(k)$ and write
$$
\operatorname{Ad}(v)X=d\iota(\xi)+n
$$
where $\iota$ is the inclusion of the pinned torus and $n$ belongs
to the sum of the positive root spaces. The choice can be made with
an additive functional $\ell:X^*(T)\to\mathbb Q$ nonnegative on the
simple roots such that for every root $\beta$,
$$
d\beta(\xi)=0\quad\Longleftrightarrow\quad\ell(\beta)=0.
$$
The coefficient of the dual number obtained by evaluating the character
on the torus tangent point gives the differential used here.

The role of the functional is to put the vanishing subsystem in standard
position without losing the positive-root condition on $n$. This
assertion does not require $X$ to be regular.
