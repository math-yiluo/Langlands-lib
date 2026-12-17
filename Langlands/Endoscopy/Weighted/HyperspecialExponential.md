# Integrality of the exponential

`HyperspecialExponentialStatement` states the last assertion of Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §4.1, p. 141, with the
hyperspecial subgroup and lattice taken from a single reductive model.
This is the integrality test used in the compact decomposition on p. 142.

Let $F$ be a nonarchimedean local field of characteristic zero and $G$ a
connected reductive group over $F$ satisfying `WaldspurgerGroupBound F G`.
An integral model $M$ over $\mathcal O_F$ with reductive total group scheme
includes a specified identification of its generic fibre with $G$. Under
this identification `M.integralPoints` is the image of $M(\mathcal O_F)$
in $G(F)$. Similarly `M.lieLattice` is the image of the Lie module of $M$.
`hyperspecialLattice M` uses `GenericLie.equiv` to view the latter inside
the same dual-number Lie algebra as the exponential graph.

For $X$ topologically nilpotent and $g$ satisfying the series identities of
`IsLieExponential G X g`, the assertion is

$$X\in\operatorname{Lie}(M)(\mathcal O_F)\quad\Longleftrightarrow\quad
g\in M(\mathcal O_F).$$

This concerns the whole hyperspecial lattice intersected with the
topologically nilpotent set. There is no hypothesis of trivial reduction
on either side. This file states the equivalence. Existence and uniqueness
of the exponential are formulated separately in `LocalExponential`.
