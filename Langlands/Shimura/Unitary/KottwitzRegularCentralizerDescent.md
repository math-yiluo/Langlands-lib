# Transport of regular centralizer models

`ordinaryCentralizerConj` is the group isomorphism on ordinary point
centralizers given by conjugating by \(g\) when \(g x g^{-1}=y\).
`CentralizerModel.conj` uses the same formula on affine test algebras
to transport a model at \(x\) to a model at \(y\). Naturality follows
because coefficient maps preserve the extension of \(g\),
multiplication, and inversion.

`CentralizerModel.ofExactNorm` transports an ordinary model at a
regular \(x\) to the twisted centralizer at \(\delta\) in the split
chart. It uses a conjugator \(h\) such that \(h^{-1}\delta\tau(h)\)
has ordered norm \(x_L\) and commutes with \(x_L\). The natural
isomorphism `splitCentralizerEquiv` of `KottwitzSplitChartCentralizer`
extends ordinary centralizer points to the coefficient extension
and conjugates them by \(h\). Composing it with the point
isomorphisms of the ordinary model gives the twisted point
isomorphisms. Both transports use the original representing group
scheme with its affineness and reductivity.
