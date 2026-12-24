# From surjectivity modulo the diagonal centre to a geometric cochain

`DescentDiagonalStatement` gives the step between (7) and (9) of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.7.7, p. 891. Here $G$ denotes the group written $\bar G_{\star,\rm SC}$
in that calculation. The conclusion concerns the barred $\bar m$ and
$\bar\alpha$ before projection to $G_{\rm SC}$ in MW's notation.

Let $F$ be a number field and $G$ an affine group scheme locally of finite
type over $F$. Use the following discrete coefficient groups with Galois action.
$$
S=G(\bar F),\qquad A=G(\bar F\otimes_F\mathbb A_F),
\qquad \iota:S\to A.
$$
Here the absolute Galois group $\Gamma_F$ has its Krull topology and acts
on the algebraic closure factor. `DescentDiagonal.Points` uses
`TwistedElliptic.GeomAdeles`, and `DescentDiagonal.action` uses
`TwistedElliptic.Adelic.action`. Write $Z=Z(S)$, and assume that
`DescentDiagonal.center`, the image $\iota Z$, is central in $A$.
`quotientAction` gives the induced actions using invariance of $Z$ and
$\iota Z$. The coefficient map `DescentDiagonal.diagonal` induces the map
$$
H^1(\Gamma_F,S/Z)\longrightarrow H^1(\Gamma_F,A/\iota Z).
$$
`DescentDiagonal.Surjective` asserts its surjectivity for classes with
locally constant representatives. This is the arithmetic input MW obtains
from [46, theorem 2.2] in the simply connected case.

Assume this surjectivity. For any locally constant cochain $\beta$ in $A$
whose defect $\sigma(\beta(\tau))\beta(\sigma)\beta(\sigma\tau)^{-1}$
lies in $\iota Z$, there exist $m\in A$ and a locally constant cochain
$\alpha$ in $S$ with
$$
\iota\alpha(\sigma)=m\beta(\sigma)^{-1}\sigma(m)^{-1}.
$$
Moreover $\alpha(\sigma)\sigma(\alpha(\tau))\alpha(\sigma\tau)^{-1}$
lies in $Z$. The order of factors in the input defect matches the inverse
cochain and agrees with the torus computation of MW. The conclusion
retains the cocycle condition modulo $Z$ without choosing a splitting of
the central quotient. The arithmetic surjectivity and centrality of the
diagonal image are hypotheses of this implication.
