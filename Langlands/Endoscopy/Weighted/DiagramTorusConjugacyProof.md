# Aligning the geometric tori of two twisted centralizers

`diagramTorusConjugacy` proves
[`DiagramTorusConjugacyStatement`](DiagramTorusConjugacy.md). In Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §5.4, p. 152, the map
$\bar\psi[y]$ uses the restriction of $\operatorname{Int}(y)^{-1}$
from $M_{y\eta y^{-1}}$ to $M_\eta$. The isomorphism $q$ below goes in
the opposite direction. The adjustment on p. 153 multiplies $y$ on the
right by an element of $M_\eta$. Here we establish the geometric torus
comparison alone, without requiring a match of pinnings or descent to $F$.

## Restriction of conjugation

Write $H$ for `n.group`, $N=h(D(K))$, and $u$ for the point of $M_K$
corresponding to $y\in M(K)$ under `baseChangeCoeffEquiv`. Compare the
closed embeddings
$$
  i=\operatorname{Int}(u)\circ h_K:D_K\longrightarrow M_K,
  \qquad f_K:H_K\longrightarrow M_K.
$$
They remain closed because closed immersions are stable under base change
and composition with an isomorphism. The lemma `mem_range` uses the
naturality of `baseChangeCoeffEquiv` and its bijectivity on source and
target to identify membership in each base-changed image with membership
in the corresponding image on coefficient points. In `conjugate_range`,
`rationalPoints_range_comp_innerIso` turns the inner automorphism into
ordinary conjugation. Thus the hypothesis $f(H(K))=yNy^{-1}$ identifies
the two images on $K$-points.

Both sources are smooth. For $D_K$ this follows by base change from
connected reductivity of $D$, and for $H_K$ it follows from the split
pinning. Since $K$ is algebraically closed, `uniqueIso` can apply
`SubgroupFunctor.IsRepresentedBy.eq_iff_algClosed_points_of_smooth` to
upgrade the point equality to equality of subgroup functors on all test
schemes. The two embeddings now represent the same functor.
`isoOfIsRepresentedBy` gives $q:D_K\simeq H_K$ with $f_K\circ q=i$.
The monomorphism $f_K$ makes the forward morphism unique and hence
determines the isomorphism.

## Right adjustment and cocharacters

For the given maximal torus embedding $j:T_g\to D_K$,
`IsMaximalTorus.comp_iso` gives maximality of $q\circ j$. The split
pinning supplies a second maximal torus $i_H:T_H\to H_K$ and ensures
that $H_K$ is smooth, connected and affine. Applying
`maximalTorusConjugacy` in $H_K$ gives $p\in H_K(K)$ and an isomorphism
of commutative group schemes $d:T_g\simeq T_H$ satisfying
$$
   i_H\circ d=\operatorname{Int}(p)\circ q\circ j.
$$
Under the point comparison, $f_K(p)$ belongs to $yNy^{-1}$, so its
coefficient point is $yay^{-1}$ for some $a\in N$. Consequently
$f_K(p)u$ corresponds to $ya$. Commuting the inner automorphism past
$f_K$ by `innerIso_hom_comp` and composing conjugations by
`innerIso_mul_hom` gives, in coefficient notation,
$$
 f_K\circ i_H\circ d
 =\operatorname{Int}(yay^{-1})\circ\operatorname{Int}(y)\circ h_K\circ j
 =\operatorname{Int}(ya)\circ h_K\circ j.
$$
Finally, `(cocharacterLattice.congr d).toIntLinearEquiv` sends each
cocharacter $\lambda$ to $d\circ\lambda$. This integral linear equivalence,
with witnesses $d$ and $a$, satisfies `IsDiagramTorusTransport`.
