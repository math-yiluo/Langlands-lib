# Merging derived cosets and averaging over the central intersection

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.2.1, p. 497, proof of (6), reduce a distribution before
applying [II] 1.10(5). `CentralReductionStatement` states the two steps
after the individual support components have been recovered by characters.
It does not assert that recovery or the final stability criterion.

Let $G$ be the connected reductive real group upstairs in a rational
chart, $d:H\to G$ its derived subgroup, and $N=d(H(\mathbb R))$.
`leftFibre N x` is $Nx$. For any subgroup $C$ of the real points of the
scheme-theoretic centre and character $\chi:C\to\mathbb C^\times$,
`centralDelta d C` is the finite group $\Delta=C\cap N$ in $C$.
In particular one can take the image of the auxiliary central torus.

For the real invariant orbital quotient $A.Q$ the theorem uses the
orbital convergence premise `Transfer.Archimedean.OrbitalStatement`
of the Endoscopy library. On its continuous dual there is a linear
action $L$ of $C$ specified by
$$
 (L(c)\delta)([f])=\delta([x\mapsto f(cx)]).
$$
There is no measure rescaling on tests. Take a subspace $M$ preserved by
this action. `centralRelations M L χ` is the complex span of
$L(c)\gamma-\chi(c)\gamma$ with $\gamma\in M$. These relations vanish
under any linear projection with $p_\chi(\gamma^c)=\chi(c)p_\chi(\gamma)$,
which is the sign convention of MW's replacement
$\chi(c)^{-1}\gamma_j^c$.

Given finitely many $\delta_x\in M$ supported on $Nx$, there is
$\varepsilon\in M$ congruent to their sum modulo these relations,
supported on finitely many $Ny$ with distinct images in $C\backslash
(N\backslash G(\mathbb R))$, and satisfying
$L(c)\varepsilon=\chi(c)\varepsilon$ for every $c\in\Delta$.
The separation condition is expressed on representatives as
$c x\in Ny\Rightarrow x=y$ for all $c\in C$. The normalization of
the finite averaging operator is
$|\Delta|^{-1}\sum_{c\in\Delta}\chi(c)^{-1}L(c)$.

This formulation isolates the part of the argument that only needs
translation invariance of $M$. It works prior to any identification
of the kernel of the central projection.
