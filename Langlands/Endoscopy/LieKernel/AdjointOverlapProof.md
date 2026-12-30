# Adjoint overlaps near the singular set

`Langlands.Endoscopy.LieKernel.adjointOverlap` proves
`AdjointOverlapStatement` of `OrbitalTruncation`. This is a geometric
estimate for the action of the rational points of a connected reductive group
over a characteristic-zero nonarchimedean local field $F$ on its rational
Lie algebra $V$. Write $gz=\operatorname{Ad}(g)z$ and denote the given Haar
measures by $dg$ and $dx$. The argument uses the Cartan cover, the local
exponential comparison and a polynomial sublevel estimate.

Write $f$ for `AdjointOverlap.coeff` and choose a compact open additive
subgroup $M$ of $V$. For the given nonzero $a$ with $a^n\to0$, take $E_n$
to be the union of the cosets of $a^nM$ meeting the zero set of $f$. By
`AdjointOverlapTube`, these sets are clopen, are invariant under $a^nM$
and contain all nonregular points. On each compact $B$ there is $C>0$ with
$$\lVert f(z)\rVert\le C\lVert a\rVert^n\qquad(z\in E_n\cap B).$$
Apply this also to singletons. Every point where $f$ is nonzero eventually
lies outside $E_n$. Such points have full measure by
`RegularGeneric.ae_coeff_adMinTrailingDegree_ne_zero`.

To prove the weighted estimate, fix $B$ and a compact open subgroup $K$ of
the rational group. Let $D$ be the compact set of `exists_directions` and
let $c$ be the positive minimum of $\lVert f\rVert$ on $D$. A compact open
additive subgroup $L$ contains both $B$ and the image of $I\times D$ under
scalar multiplication, where $I$ is the closed unit ball of $F$.

For each $g$ choose $v\in D$ with $gv\in D$. Then
$S=\{z\in L:gz\in L\}$ is stable under translation by $tv$ for every
$t\in I$, since both $tv$ and $t(gv)$ lie in $L$. In linear coordinates
$f$ is homogeneous, and $\lVert f(v)\rVert\ge c$. Apply `fraction` from
`AdjointOverlapLines` with $T=B\cap E_n$ to obtain
$$
 dx\{z\in B\cap E_n:gz\in B\}
 \le dx(T\cap S)\le A\rho^n dx(S)
$$
with $A>0$, $0<\rho<1$ independent of $n,g$. Finally
`AdjointOverlap.volume` bounds $dg(KgK)\,dx(S)$ by a constant $H>0$
independent of $g$. Multiplication gives the bound
$$
 dg(KgK)\,dx\{z\in B\cap E_n:gz\in B\}\le AH\rho^n
 \qquad(n\ge 0,\ g\in G(F)).
$$
The Haar measures may be normalized independently.
