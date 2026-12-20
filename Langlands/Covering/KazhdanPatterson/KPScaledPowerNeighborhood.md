# A small sheet and the Weyl ratio for the power map

For a locally split cover in the determinant-twisted coordinates of `kpTwistedStarMap` over a characteristic-zero nonarchimedean local field, `kpScaledPowerNeighborhood` gives a compact open subgroup $S$ of the cover, a neighborhood $W$ of one downstairs and a positive real number $d$. The projection is injective on $S$. A conjugate of an element of $S$ belongs to $S$ whenever its projection belongs to the image of $S$.

The neighborhood $W$ lies in that image and contains no scalar $n$th root of unity except one. For $x\in W$ with $x^n$ regular semisimple, the corrected star lift belongs to $S$ and the absolute Weyl factors satisfy
$$
\Delta(x^n)=d\,\Delta(x).
$$
No unit condition on $n$ in the valuation ring is required.

## Derivation

Translate the conjugation-equivariant section of `kpInvariantSection_one` by a kernel element so it takes one to one. Its image is open by the local homeomorphism property of projection. Van Dantzig's theorem gives $S$ inside this image. Equivariance and uniqueness of the lift in the image give the assertion on conjugates.

For $L(x)=\sum_{i=0}^{n-1}\operatorname{Ad}(x)^i$, the determinant is continuous in matrix coordinates and $L(1)=nI$ is invertible. Thus $|\det L(x)|$ is constant near one. The identity `kpRegularPowerJacobian` for the Weyl discriminants gives the asserted ratio with $d=\sqrt{|\det L(1)|/|n|^r}$ in rank $r$. Intersect with the open image of $S$, exclude the finitely many other scalar roots, and shrink using `kpSmallStarSign` and local constancy of the determinant correction. On the regular-power locus the star map then gives the $n$th power of a lift in $S$.
