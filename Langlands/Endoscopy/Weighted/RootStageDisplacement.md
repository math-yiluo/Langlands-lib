# Integral displacement in a root coordinate

`RationalLie.PoleDisplacement` isolates the displacement condition of
`ToralPoleLine`. For a local field $E$ with chosen uniformizer $\varpi$,
a Lie vector $z$ and a parametrized family $u(s)$ of rational points, it
asks for one integral vector $X$ such that for every $s\in E$,
\[
  \operatorname{Ad}(u(s)^{-1})z = z+(s\varpi)X.
\]
`poleDisplacement_of_image` proves this by an injective semilinear map
$f$ with coefficient map $\sigma$. Suppose the change after applying $f$
is $\sigma(s)d v$. Take $X$ to be the change at $s=1$ divided by
$\varpi$. It suffices that every vector mapping to
$\sigma(\varpi)^{-1}d v$ be integral. Injectivity then gives the formula.

`LocalLevi.ToralModel.upperAt_displacement` applies this argument to a
finite unramified stage $Q$ covering the pinned quotient. Assume the
integral Levi hypothesis, an integral kernel-fixed root lift and a stage
point $g$ diagonalizing a rational vector $x$ with toral coordinates $Z$.
Use $z=\operatorname{Ad}(g)x_{Q.K}$ and the upper root coordinate
`upperAt`. In the separable closure `upperAt_action` computes the change
using the binary upper action on the toral tangent and compatibility of
base change with the adjoint action. The vector $v$ is the transported
upper root vector and $d$ is the value of $Z$ on the corresponding root.

If $\nu(d)\geq 1$ in the base normalization, the ratio of $d$ to the
stage uniformizer is integral. Indeed the base uniformizer divided by the
stage uniformizer is integral by unramifiedness, and the base uniformizer
has value one. Primitivity of the upper vector gives geometric lattice
membership, which `towerImage_mem_iff` detects at the stage.

This is a derived ingredient for the order-two Levi discriminant in
Halleck-Dubé, Lemma 16.21, pp. 159–160. It gives the bound needed to
apply simple-pole translations to integral diagonal vectors. It does
not require a choice of chamber or compute the number of cosets.
