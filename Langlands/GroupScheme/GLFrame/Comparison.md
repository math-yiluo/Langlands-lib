# General linear torsors on affine bases

`Langlands.GroupScheme.GLFrame.ComparisonStatement` asserts that for each
natural number $r$ there exists a `Comparison r`. This gives an equivalence
`Comparison.equivalence` for every commutative ring $R$ between

* finite projective $R$-modules of constant stalk rank $r$ with linear
  isomorphisms, and
* left fppf torsors under $\mathrm{GL}_r$ over $\operatorname{Spec}R$ with
  equivariant isomorphisms.

The forward functor $F_R$ has the affine point descriptions of
`GLFrame.Realization`. For $f:R\to S$, the points over $f$ of $F_R(P)$ are
naturally identified with the $S$-linear isomorphisms
$S^r\simeq S\otimes_R P$. The left action is inverse precomposition. Module
isomorphisms act by postcomposition after extending scalars. The section
`standardPoint` of the torsor of $R^r$ restricts at every $f$ to the coordinate
frame `standardFrame f r`.

The natural comparisons $\alpha_f(P):f^* F_R(P)\simeq F_S(S\otimes_R P)$
come with the two equations of `GLFrame.Transport` on points, including the
one for a chosen trivialization carried along a commutative square. The
following coherence conditions fix the identifications used here.

* The identification of the pulled-back group with $\mathrm{GL}_r$ agrees
  with `baseChangeIdIso` for identities. For maps $f:R\to S$ and $g:S\to T$
  its two successive applications agree with `Descent.pullbackComparison`
  followed by the identification for $g\circ f$. These equations use the
  identity and composition laws of $\operatorname{Spec}$.
* For the identity, $\alpha_{1_R}(P)$ followed by $F_R$ of the unit
  isomorphism $R\otimes_R P\simeq P$ gives the projection to $F_R(P)$.
* For $g\circ f$, pulling back $\alpha_f(P)$ along $g$ and then applying
  $\alpha_g(S\otimes_R P)$ gives the same underlying scheme map as first
  comparing the iterated pullback to the direct one by
  `FppfTorsor.pullbackComparison`, then applying $\alpha_{g\circ f}(P)$,
  then applying $F_T$ to $T\otimes_R P\simeq T\otimes_S(S\otimes_R P)$.

The last two equations are on the scheme maps underlying torsor arrows.
Changing the group along its canonical isomorphism leaves the underlying
scheme unchanged. The statement is the affine frame classification with
explicit scalar extension data, formulated internally for use with chosen
sections. It includes nonreduced rings and imposes no lower bound on the rank.
