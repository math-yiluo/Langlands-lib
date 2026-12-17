# The trace determinant of the split order in real skew coordinates

Take a finite dimensional simple rational algebra $B$, a stable full order
$\Lambda$ for $\sigma$, and an invertible symmetric element $a$ with adjoint
$\tau$. Use the hypotheses of `HermitianSplitLie` on $M$, the split order
$\Gamma$ and the level $N$. Let $b$ be a basis of the rank $m$ integral
skew lattice of $\Lambda$. Extending to $\mathbb Q$ and then to $\mathbb R$
gives `frameRealSkewBasis` in the real skew space for $\sigma$.
Write $\beta$ for the image of this basis in the real skew space for $\tau$
under left multiplication by $a^{-1}$, as in `IsFrameLineTwist.lineBasis`.

The basis `IsEvenFrameLattice.lieBasis` of $N\Gamma\cap\mathfrak{gu}(B,\tau)$
is induced by the integral coordinates of `IsEvenFrameLattice.lieEquiv`.
For this basis, `lieBasis_det` computes the rational Gram determinant,
viewed in $\mathbb R$, as
$$
N^2 \dim_{\mathbb Q}(B)\, ((NM)^2)^m\,
\det\big(\operatorname{Tr}_{\mathrm{reg}}(\beta_i\beta_j)\big)_{ij}.
$$
The trace is that of left multiplication. The scalar vector $N1$ is
orthogonal to the skew vectors because the regular trace is invariant
under $\tau$. The skew vectors become $NM\beta_i$ over $\mathbb R$ by the
adjoint change of coordinates. Scalar extension of the trace therefore
identifies the lower block with $(NM)^2$ times the real skew Gram matrix.
Taking the block determinant gives the formula. `abs_traceGramDet` gives
its absolute version for any integral basis by applying
`abs_traceGramDet_eq_relIndex_sq` to the identity inclusion of this lattice.
