# Which components distinguish rational classes?

The `AtCycle` condition in `RowAt.ProjectsTo` includes row diagrams for a geometric datum with the [torus correspondence](../TransferFactor/ToralRelativeStatements.md). This hypothesis enters the component criteria through the cycle label.

This computes the finite dual group used for regular inversion in the torus
case of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.4.9, pp. 91–92, (4)–(5). It gives a criterion for the occurrence of
all the [cycle labels](CycleLabels.md) in terms of the image of the fixed
dual centre.

## The quotient

Let $G$ be connected reductive over a nonarchimedean local field $F$ of
characteristic zero. Suppose the **full** twisted centralizer of a regular
point is a torus $T$, with inclusion $i:T\to G$. Write $S$ for the
[group of rational classes](RowKernel.md), the neutral fiber of
$i_*:H^1(F,T)\to H^1(F,G)$. Then `RegularModel.centralQuotient` is the
following isomorphism of groups,

$$
\frac{\pi_0(\widehat T^\Gamma)}
 {\operatorname{im}(Z(\widehat G)^\Gamma\longrightarrow \pi_0(\widehat T^\Gamma))}
\ \simeq\ \operatorname{Hom}(S,\mathbb C^\times).
$$

The dual centre is the complex dual of the algebraic fundamental group
with its Galois action. Its map to the dual torus is
[`fixedCentreRestriction`](../LocalDuality/TorusRestriction.md), induced by
$i$ on cocharacters. On a representative $s\in\widehat T^\Gamma$ the
isomorphism gives the positive local Tate character restricted to $S$.

To see this, let $f$ be the composition of the local class map of $T$ with
the map to the torsion coinvariants of $\pi_1(G)$. Naturality and normalization
of the [reductive invariant](../LocalDuality/ReductiveInvariant.md) show
that $f(x)$ is the invariant of $i_*x$. By injectivity its kernel is $S$.
For a fixed dual central point $z$, the evaluation of its restriction on $x$
is the evaluation of $z$ on $f(x)$ by functoriality of torsion coinvariants.
Thus the image of the fixed centre annihilates $S$.

Conversely a character of $H^1(F,T)$ trivial on $S$ factors through the
image of $f$. It extends from this image to the full finite group of torsion
coinvariants by finite abelian duality. The fundamental group is finitely
generated since a cocharacter lattice surjects onto it. Hence
[component duality](../LocalDuality/Components.md) realizes the extension by
a fixed dual central point. Injectivity of torus duality now identifies the
original component with the component of its restriction. This proves
`componentCharacter_ker`. Every character of $S$ extends to $H^1(F,T)$,
so `componentCharacter` is surjective. Taking its quotient gives the claimed
isomorphism. The argument needs no quasi-split hypothesis.

## Rows

`RowAt.ProjectsTo` requires evaluation by a dual cycle on the full torus
with the identity coefficient map, and an adjoint [Weil projection](WeilDual.md)
whose point gives the specified class in the quotient. The cycle label is
its image under `centralQuotient`. Thus if every quotient class occurs then
the rows have full variation. If every row has such a projection the converse
also holds. Indeed full variation supplies the character of each quotient
class, and uniqueness of the label together with injectivity of
`centralQuotient` recovers that class from any projection of the row.
The criterion does not construct the matching rows or the projection data.
