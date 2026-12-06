# Detection by norm-one block Levi pairings

Throughout, \(F\) is a number field whose additive adele quotient
\(F\backslash\mathbb A_F\) is compact, and
\(n=\sum_{i=0}^{k}(d_i+1)\) is a block shape with \(k+1\ge 1\) blocks, each of
positive size \(d_i+1\).

`GeneralLinearBlockLeviPairingDetectionStatement` concerns the standard parabolic
attached to this block shape of \(\mathrm{GL}_n\). Let \(f\) be continuous, left
invariant under the parabolic quotient subgroup and cuspidal along this parabolic.
For every relative split point \(a\) and standard compact point \(k\), suppose the
slice \(m\mapsto f(mak)\) belongs to \(L^2\) on the norm-one rational Levi
quotient. Suppose its pairings with all pure products of realized cuspidal block
coefficients with trivial split-centre action vanish. Then \(f\) vanishes almost
everywhere on the ambient norm-one group for Haar measure.

The result combines `leviFibreCuspidality`,
`generalLinearBlockLeviSliceSeparation` and `relativeCorootIwasawaMeasure`.
The proof first applies Levi fibre cuspidality to each \(a,k\) slice. Rational
invariance of each block coefficient identifies evaluation at the chosen
representatives of the block quotients with evaluation on the blocks of the
chosen Levi representative. The Levi pairing thus supplies the product tests
for slice separation.

The continuous descent of a slice to the norm-one rational Levi quotient then
vanishes everywhere because its Haar quotient measure is positive on nonempty
open sets. In the relative Iwasawa coordinates \(u a m k\), left unipotent
invariance removes \(u\) and the relative split centre commutes with \(m\).
The pullback of \(f\) to these coordinates therefore vanishes everywhere.
The Iwasawa measure identity transfers this vanishing to ambient Haar measure.
