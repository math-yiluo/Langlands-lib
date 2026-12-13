# Proof of compact Cartan transport along a finite central covering

`compactCartanCoverExistence` proves `CompactCartanCoverExistenceStatement`.
Write $D$ for `IsFiniteCentralCover.lieEquiv`, the Lie algebra equivalence
from the covering group to the base group. Take the image of the given
Cartan $\mathfrak t$ under $D^{-1}$ and call it $\mathfrak s$. The Lie
algebra equivalence $f:\mathfrak t\to\mathfrak s$ obtained by restricting
$D^{-1}$ has underlying inverse linear map $e$ in the required direction.
For $X=f(Y)$, `IsFiniteCentralCover.map_exp` gives
$$p(\exp_H X)=\exp_G(DD^{-1}Y)=\exp_G Y=\exp_G(eX).$$

Together with the hypotheses on $p$ and the maximal compacts this proves
`IsCompactCartanCover` before any compactness check on $\mathfrak s$.
`LieSubalgebra.isCartanSubalgebra_map` transports the Cartan property.
For $X\in\mathfrak s$, `IsCompactCartanCover.lieEquiv_apply` identifies
$DX$ with $eX\in\mathfrak t$, hence $DX$ lies in the downstairs compact
Lie algebra. Now `IsCompactCartanCover.lieEquiv_mem_realKAlgebra_iff`
gives the corresponding membership for $X$ upstairs.

This argument supplies the Cartan identification in the setting of Knapp
(1986), Theorem 9.20, printed pp. 310–311, and Borel–Wallach (2000),
II.5.1 and the proof of II.5.4, printed pp. 40–41. Once the covering
and the maximal compact compatibility are given, the proof works equally
for the semisimple case and in the presence of a central torus. It uses
neither a classification of representations nor connectedness.
