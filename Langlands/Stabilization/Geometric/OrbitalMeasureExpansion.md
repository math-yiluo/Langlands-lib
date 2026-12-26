# Finite expansions by orbital measures

Let $G$ be a locally compact second countable Hausdorff group and $\mu$ a
conjugation invariant $\sigma$-finite Borel measure. Choose a finite family
of pairwise nonconjugate elements $x_i$. For each, fix a nonzero regular
right invariant Borel measure $m_i$ on $G_{x_i}\backslash G$. The definitions
`image`, `Converges` and `eval` for `OrbitalLift.QuotientMeasure` use the
map $p_i(G_{x_i}g)=g^{-1}x_i g$. They give its image measure, the condition
of integrability on the quotient and the orbital integral, respectively.

If almost every point for $\mu$ is conjugate to some $x_i$,
`OrbitalMeasureExpansionStatement` gives finite nonnegative scalars $c_i$
such that

$$\mu=\sum_i c_i(p_i)_*m_i,\qquad
c_i\ne0\iff \mu(\operatorname{Cl}(x_i))\ne0.$$

Here $\operatorname{Cl}$ denotes the conjugacy class. Every complex function
integrable on each orbital quotient is integrable for $\mu$, and its integral
is the sum of its orbital integrals with the same weights.

A second criterion uses a map $a\colon U\to G$ from a topological space
and a dense subset $D\subseteq U$. Suppose the classes of the $x_i$ cover
$a(D)$ and, for $\mu$-almost every $y$, the parameters mapping into the
class of $y$ contain a nonempty open subset. Then the expansion holds, and
each nonzero weight belongs to a class with such an open set of parameters.

This is derived from `ConjugacyMeasureStatement` by restricting to the
individual classes. For ordinary induction in Arthur, *A stable trace
formula I*, §2, pp. 30–34, the intended parameters are points of a
unipotent radical and the dense subset comes from weak approximation.
The criterion places the open-set hypothesis on almost every point of a
measure before its expansion. It does not assert this hypothesis for a
particular parabolic integral.
