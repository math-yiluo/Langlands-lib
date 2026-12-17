# The linear local Picard group, its neutral component and its dimension

`Langlands.Ngo.LinearSpringer.PicardGeometryStatement` assembles the geometric
part of the linear calculation in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Publ. Math. IHÉS **111** (2010), §§3.6.2–3, printed p. 46,
[doi:10.1007/s10240-010-0026-7](https://doi.org/10.1007/s10240-010-0026-7).

Let $k$ be algebraically closed. For $P$ monic of positive degree over
$R=k[[t]]$ and separable over $k((t))$, put $B=R[z]/P$, $E=B[1/t]$ and
let $D$ be the normalization of $B$ in $E$. Fix finite $R$-bases of $B$ and
$D$. Write $F$ and $G$ for the affine Grassmannians of their unit group
schemes in the framed torsor model.

Both admit ind-scheme presentations with finite type stages. There is a
commutative group law on $F$ compatible with multiplication on loops, and a
natural map $p:F\to G$ compatible with the inclusion of units on loops over
all test algebras. The inverse image of the trivial class under $p$ is
represented, with its group law, by an affine commutative group scheme $Q$
of finite type over $k$. For the resulting presentation $X$ of $F$,
\[
  \dim X=\dim Q=\operatorname{length}_R(D/B)=\delta(P).
\]
The first dimension is the ind-scheme dimension and the second is the
Krull dimension of the underlying space.

On geometric points there is an exact sequence
\[
  1\longrightarrow Q(k)\longrightarrow F(k)
    \xrightarrow{w} E^\times/D^\times\longrightarrow 1.
\]
The map on a loop class takes the corresponding generic unit modulo
$D^\times$, using the generic algebra isomorphism extending $B\to E$.
The fibres of $w$ are exactly the connected components for the topology
induced by $X$. In particular $Q(k)$ maps onto the component of the identity.
This identification of connected components concerns geometric points. The
representation of the kernel by $Q$ applies to all affine tests.
