# Rationality of the splitting on simple root groups and tangent lines

`Langlands.Endoscopy.Tempered.RationalSplittingPinningStatement` compares
the rational splitting convention in the transfer factor with the tangent
vector convention in the Kostant calculation. It is a derived compatibility
needed to use the same pinning for the regular nilpotent comparison in
AGIKMS, arXiv:2410.13504v3, Appendix D.4, pp. 188–189.

Let $K/F$ be a field extension with $K$ algebraically closed of
characteristic zero. Let $M/F$ be an affine group scheme locally of finite
type with Galois pinning data $P$ over $K$. Then
`TransferFactor.IsRationalSplitting P` is equivalent to
`Weighted.KostantGalois.PreservesPinning σ P` for every $F$-automorphism
$\sigma$ of $K$.

Both conditions require that $\sigma$ preserve the base of the root datum.
The first requires that $\sigma$ send each normalized simple root group
point of coordinate $c$ to the point of coordinate $\sigma(c)$ at the
transported root, for every choice of normalized maps. The second requires
that its action on the Lie algebra send each pinned simple root vector to
the corresponding vector at the transported root.
