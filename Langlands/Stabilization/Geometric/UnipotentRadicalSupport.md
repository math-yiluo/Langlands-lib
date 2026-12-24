# Rational support from an open set in the unipotent radical

## Geometry of the intersection

Fix a global Levi embedding $m:M\to G$, a component $M_i$ and a finite set
$V$ of places of a number field $F$. For a rational homomorphism from $U$
into a component of $G$, `GlobalKGroup.coefficientImage` applies it to points
over the completions, then uses the base change equivalences and the chosen
localization isomorphisms. The result belongs to the tuple of local components
of the specified global target.

For $x\in M_i(F)$ and $c\subset G_V(F_V)$,
`GlobalLeviEmbedding.HasOpenRadicalIntersection` requires a rational parabolic
$P$ of the target component, with the given Levi inclusion factoring through
$P$, and a geometric unipotent radical $U$ of $P$ for which

$$\{z\in\prod_{v\in V}U(F_v)\mid m(x)z\in c\}$$

has nonempty interior. The tuple index is retained in this membership test.
The topology is the product of the regular-function evaluation topologies on
the radical parameters.

The first assertion of `UnipotentRadicalSupportStatement` says that if $x$ is
unipotent, then such a $c$ contains the localization of a rational unipotent
point of the target component. This part allows any $V$ and any subset $c$.
It combines weak approximation for the radical with preservation of unipotence
on its translate.

## Application to ordinary induction

Take an induction $I$ of coefficient cases, a family $Q$ of measured rational
unipotent lifts for the Levi and hyperspecial levels outside $V$ in the target.
For every source lift $y$, assume that each nonzero adjoint restriction
coordinate on the target unipotent range is orbital, with the open intersection
above for the rational unipotent factor $s_y^{-1}x_y$ of the lift. Then all
these coordinates are on the discrete elliptic range.

Suppose also that $I$ has semisimple support. Let $P$ now denote a finite
family of measured lifts for $G$, indexed bijectively by the rationally
represented unipotent labels with the specified factor classes. Write
$e_x,\mu_y$ for the orbital indices of the respective lifts and $P_x,Q_y$
for their measure ratios. A matrix $b$ evaluates the source orbital integrals
on all constant terms by the corresponding linear combinations of target
integrals if and only if

$$b_{yx}=Q_y\,\operatorname{res}_{\Gamma}(e_x,\mu_y)/P_x.$$

This is a derived application of `UnipotentInductionRowStatement` to the
ordinary induction terms of Arthur, *A stable trace formula I*, §2, pp. 30–34.
The local orbital support and open intersection are hypotheses. The statement
does not derive them from a local formula for the constant term.
