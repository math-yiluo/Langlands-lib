# Deriving the linear discriminant hypotheses from twisted conjugation

`twistedLogDiscriminant` proves
[`TwistedLogDiscriminantStatement`](TwistedLogDiscriminant.md) by applying
`twistedLogDiscriminantOfJordan` to `jordanLogarithm` and `jordanDiscriminant`.
The latter compares the absolute values of the two determinants before
taking square roots. It also supplies the equality of the square-root
factors used in the orbital integrals.

`twistedLogDiscriminantOfJordan` starts with $\delta=g\xi$. Let $\alpha$
act as conjugation by $\xi$ and $\beta$ as conjugation by $\delta$ on
rational points. The commuting factors give $\alpha(g)=g$, and the
identity $\beta=\operatorname{Int}(g)\circ\alpha$ holds on rational
points. Density in the connected reductive group upgrades this to an
identity of group scheme morphisms. Naturality of inner automorphisms
and $\alpha(g)=g$ imply that $\alpha$ and $\beta$ commute. Differentiation
therefore gives commuting maps with
$d\beta=\operatorname{Ad}(g)d\alpha$.

`JordanLogarithmStatement` transfers the prime-to-$p$ order bound for
$\xi$ to $\alpha$. Applying `primeToFixed` to $k:D\to G$ gives the same
bound for $d\alpha$, identifies its fixed space with the image of $dk$,
and shows that $k$ induces a closed embedding on rational points.
If $Y$ is a subgroup logarithm, its exponential $u$ satisfies $k(u)=g$.
The embedding reflects convergence of the powers $u^{p^n}$ to the
identity. Thus $u$ is topologically unipotent, and
`JordanDiscriminantStatement` gives the fixed-space and discriminant
comparisons.
