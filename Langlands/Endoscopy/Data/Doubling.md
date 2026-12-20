# A matrix realization of a twist of order dividing two

Arthur, *The Endoscopic Classification of Representations*, §3.2,
printed p. 136, uses the dual automorphism of $GL_N$ acting trivially on
the Galois factor. This module gives an internal matrix construction for
such an action. It also works when the extension is presented as a subgroup
of a product and the action on the matrix factor preserves that subgroup.

Let $L\subset GL_n(\mathbb C)\times W$ be a `MatrixLGroup`. Suppose
$\theta$ is a continuous involutive automorphism of $GL_n(\mathbb C)$ and
$(x,w)\in L$ implies $(\theta(x),w)\in L$. Define
\[
 d(x)=\begin{pmatrix}x&0\\0&\theta(x)\end{pmatrix},\qquad
 S=\begin{pmatrix}0&I_n\\I_n&0\end{pmatrix}.
\]
`double` is the `TwistedMatrixLGroup` with extension
$\{(d(x),w)\mid(x,w)\in L\}$ and twist $S$. The block order comes from
`finSumFinEquiv`. The projection to $W$ is unchanged. The map $d$ is
faithful by extraction of the first block, and continuous by continuity of
the block diagonal map on matrices and on their inverses.

Block multiplication gives $S^{-1}=S$ and
$S d(x) S^{-1}=d(\theta(x))$. Thus both conjugations preserve the
extension. Its fibre over $1$ is $d(\widehat G)$ for the original dual
group $\widehat G$, hence connected as the continuous image of a connected
group. `mem_extension` and `mem_dual` express these two image descriptions.

This only changes the matrix realization. For example, the normalization
of Arthur (3.2.4), printed p. 135, is
$\iota(G,H)=|\pi_0(\kappa_G)|^{-1} k(G,H)b(G,H)^{-1}|\operatorname{Out}_G(H)|^{-1}$
in the notation of [Global](../../Stabilization/Coefficient/Global.md).
No index or measure factor is inserted for the two blocks. The construction
does not evaluate this coefficient.

## Source

- `arthur-2013-endoscopic-classification`, §3.2, printed pp. 133, 135–137, (3.2.2) and (3.2.4)–(3.2.6), SHA-256
  `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
