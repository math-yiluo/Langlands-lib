# Compact conjugation and changes of pinning

`RealEllipticDescentStatement` asks for a point $t$ of the complex spin torus in type $D_{m+1}$, with $m>0$, fixed by the last-coordinate diagram involution. It prescribes the values $\alpha(t)=c_\alpha$ at the positive roots of coroot height one. The scalars are complex units and agree under the diagram involution on those roots. Values of $c$ away from height one impose no conditions. The file states this lifting assertion and uses it as a hypothesis.

The assertion comes from the change of pinning in the elliptic splitting calculation. One can prescribe the last vector coordinate to be one and solve the successive ratio equations backwards. The two fork equations then agree, and the fixedness criterion `EllipticSpin.project_fixed` applies to any spin lift of these coordinates. This is an auxiliary type D calculation for the normalization of Kottwitz, *Transfer factors for Lie algebras*, Lemma 4.3, and the twisted comparison in Kaletha–Mezo, Lemma 6.10.5, in the setting of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1.

## The opposition word on the spin torus

`pull` precomposes a weight by a cocharacter automorphism. Precomposing a torus point by `pull` gives the action `move`. For a word whose successive transported simple coroots enumerate the positive coroots, `prefix_ratio` proves that the product through a prefix $w$ of the corresponding coroot evaluations at the simple values of $t$ is $t/w(t)$. Each new factor is the translate of the ratio for one reflection, so the intermediate terms cancel.

Assuming the word and signed-axis assertions and an empty remaining set, `opposition` computes the final pullback as negation composed with `outer`. Here `outer` is the diagram involution for even $m$ and the identity for odd $m$. Equality on the doubled coordinate axes suffices on the full weight lattice because every doubled cocharacter expands in those axes and the integers have no two-torsion. Consequently opposition carries quasi-split conjugation to compact conjugation and sends a diagram-fixed torus point to its inverse. For the lift above, the full ratio is therefore $t^2$, giving diagram invariance of the scale correction in `scale_product`.

## Descent along a normalized diagonalizer

`point_product` expands a torus point in the cocharacter basis. This extends transport by the representatives from one-parameter subgroups to the whole torus in `transport`. If the normalized diagonalizer $g$ satisfies $g^{-1}S(g)=\iota(z)n$ with $n$ the final representative, `compact` now computes the real action on the conjugated torus. The torus factor $\iota(z)$ disappears by commutativity. Regularity shows that any diagonalizer of the indicated real translate differs from $g$ by a real left factor and a torus right factor, so `compact_of_real_conjugate` gives the same real action there.

If the diagram action preserves the two radicals and fixes the initial Lie element and the section element, uniqueness forces it to fix $g$. The scale and frequency corrections are fixed, so commutation with $S$ and cancellation in the cocycle identity force the diagram action to fix $n$ too.

`EllipticDescent.twisted` uses `EllipticKostant.cocycle` and these deductions in `EllipticWord.twisted`. It obtains a cycle representing the transported phase correction with trivial class. This conclusion assumes the Kostant, word, signed-axis and lifting assertions, the stated pinning, coordinate and rationality data, strictly decreasing positive frequencies, positive real simple scales, existence of a normalized diagonalizer, and the displayed compatibilities of the real and diagram actions. In particular the chosen diagonalizer $h$ of the real translate is still assumed diagram-fixed.
