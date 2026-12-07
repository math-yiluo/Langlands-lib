# Compact charts for adjacent singleton swaps

The two factorizations specialize `adjacentSignedChart_factor` to the actual compact
matrices of the real and complex rank-one integrals. These are matrix identities for
the signed Weyl representative in `Archimedean.Basic`.

Over \(\mathbb R\), \(z=\cot\theta\) and \(r=(\sin\theta)^{-1}\). The identity
\(\sin^2\theta+\cos^2\theta=1\) gives \(r^2=1+z^2\). The two compact rows follow
from `RealBlockRotation.blockRotation_apply`.

Over \(\mathbb C\), \(r=\sqrt{1+|z|^2}\). The block entry lemmas for
`ComplexBlock.blockMat` identify the compact factor with the embedding of
`ComplexUnitary.chartCompact z`. Its first row is \((\bar z,-1)/r\), and its
second row is \((1,z)/r\).
