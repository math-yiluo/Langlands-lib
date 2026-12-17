# Geometric components of the linear local Picard group

`Langlands.Ngo.LinearSpringer.BranchComponentsStatement` gives the component
calculation in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS **111** (2010), §3.6.2, printed pp. 45–46,
[doi:10.1007/s10240-010-0026-7](https://doi.org/10.1007/s10240-010-0026-7).

Let $k$ be algebraically closed and $P$ monic of positive degree over
$k[[t]]$, separable over $k((t))$. Write $B=k[[t]][z]/P$, $E=B[1/t]$
and $D$ for the normalization in $E$. Choose finite bases for $B,D$ over
$k[[t]]$. Write $F,G$ for the functors of framed torsors under the
corresponding unit group schemes. Their geometric points identify with
$E^\times/B^\times$ and $E^\times/D^\times$. On $F$ the identification
comes from the generic algebra isomorphism carrying $1\otimes a$ to the
image of $a$ in $E$. There exists a natural map compatible with the change
of group on loops over every coefficient algebra. Every such map induces
on geometric points the projection
\[
  E^\times/B^\times \longrightarrow E^\times/D^\times.
\]

For any ind-scheme presentations of $F,G$ with the stages of $G$ of finite
type, $G(k)$ is discrete and the projection identifies the connected
components of $F(k)$ with $E^\times/D^\times$. In particular the component
of the identity consists of the classes of integral units of $D$. The
topology here is the final topology on rational points of stages. The
conclusion is a bijection of components with the indicated quotient,
whose group structure and canonical basis are described separately by
`BranchBasisStatement`.

This formulation separates the geometric calculation from existence of
ind-scheme presentations. It is derived from constancy under extension of
algebraically closed fields for normalized classes and interpolation of
units of $D$ on the principal open where the constant coefficient of the norm is
invertible. The latter argument works without a restriction on the
characteristic or separability of $P$ modulo $t$.
