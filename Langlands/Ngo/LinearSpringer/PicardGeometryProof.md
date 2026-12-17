# The neutral component and dimension of the linear local Picard group

`Langlands.Ngo.LinearSpringer.picardGeometry` proves
[`PicardGeometryStatement`](PicardGeometry.md). Let $k$ be algebraically
closed, $R=k[[t]]$ and $K=k((t))$. For a monic polynomial $P$ of positive
degree over $R$, separable over $K$, put $B=R[z]/(P)$ and $E=K[z]/(P)$.
Write $D$ for the normalization of $B$ in $E$. Choose finite $R$-bases of
$B$ and $D$, and let $F$ and $G$ be the framed torsor functors of their
respective unit group schemes.

## Presentations and dimension

The proof applies `picardGeometry_of_kernel` to
`Langlands.GroupScheme.Loop.smoothAffineGrassmannianFiniteType` and
[`glPicardKernel`](GLPicardKernelProof.md). The first theorem gives
presentations $X$ of $F$ and $Y$ of $G$ by finite type stages since both
unit group schemes are smooth and affine. Equip both functors with the
group laws from `picardLaw`. Take the map $p:F\to G$ from
[`branchComponents`](BranchComponentsProof.md), which on loop classes
over every test algebra is induced by $B\to D$. The second theorem gives
a commutative affine group scheme $Q$ of finite type over $k$, of dimension
$\delta$. Its points over each $k$-algebra embed naturally in $F$ as the
fibre of $p$ over the trivial framed class.

The homomorphism of unit group schemes is generically invertible by
`isIso_baseChange_unitsMap`. By `branchGrassmannian`, every class of $G$
over an algebraically closed extension of $k$ comes from $k$. Applying
`constantOnDomains_of_fields` to $Y$ gives constancy over integral domains.
Hence [`KernelPresentation.dim_eq`](../../GroupScheme/Loop/KernelDimension.md)
applies, using `fieldCosetComparison` to pass between loops and framed
classes over fields. It gives the first equality below. The dimension of
$Q$ and [`normalizationColength`](NormalizationColengthProof.md) give the
remaining equalities.

\[
  \dim X=\dim Q=\operatorname{length}_R(D/B)=\delta=\dim_k(D/B).
\]

## The component map on geometric points

Use the topology on $F(k)$ induced by $X$. The theorem `branchComponents`
gives bijections $q:E^\times/B^\times\to F(k)$,
$r:E^\times/D^\times\to G(k)$ and
$v:\pi_0(F(k))\to E^\times/D^\times$. Compose the projection to components
with $v$ to obtain $w$. For $a\in E^\times$ the compatibility formulas give

\[
 w(q([a]_B))=[a]_D,\qquad p_k(q([a]_B))=r([a]_D).
\]

On a loop, the unit $a$ is computed by `algebraPointsEquiv` followed by
the generic isomorphism $K\otimes_R B\simeq E$ extending `orderMap`.
Every point is a loop class by `fieldCosetComparison`. Since `loopClassHom`
preserves products, the first formula on representatives makes $w$ a
homomorphism. It is surjective and its fibres are exactly the connected
components by construction.

The two formulas imply $r\circ w=p_k$. To see that $r(1)$ is the trivial
framed class, evaluate this identity on the image of $1\in Q(k)$ and use
`KernelPresentation.range`. Injectivity of $r$ and the same range criterion
then identify $\ker w$ with the image of $Q(k)$. Taking the fibre of $w$
through the identity identifies this image with the neutral component.

These are the geometric component and dimension assertions in Ngô,
[*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
Publ. Math. IHÉS **111** (2010), §§3.6.2–3, p. 46
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The proof uses generic separability without the degree bound of §3.6.
The discriminant formula in §3.6.3 is a separate assertion.
