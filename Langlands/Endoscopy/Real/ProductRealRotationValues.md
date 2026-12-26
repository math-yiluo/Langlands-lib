# Oriented character values over an elliptic rotation orbit

`Frame.rotationCharacterValues` takes the image of the [set of Cartan lifts](ProductRealFrameRepresentatives.md) of a real isometry under the sum of regular characters, once per oriented equivalence class. The summation has unit weights. Its definition leaves the choice of a lift open and allows an empty image.

Suppose the orthogonal section matches the discrete data, the compact Cartan is connected, and the frame forms are real linearly independent. Let $a$ have nonzero denominator and let $\delta$ lie in the [charted geometric orbit](ProductRealOrbitLabels.md) of $a$. For a chamber $C$ and a move $b$ whose exponent belongs to the oriented spectrum, `rotationCharacterValues_eq` gives the singleton

$$
\left\{q\frac{A_{C,b}(a)}{D(a)}\right\},
$$

where $q$ is `identityComponentCartanNumeratorSign P P hc`, $A_{C,b}$ is the [parity alternant](ProductRealAlternant.md), and $D$ is the type D denominator. Neither the real class of $\delta$ in that orbit nor the chosen lift enters this expression.

Indeed, `regular_of_mem_rotationLifts` allows `classSum_eq_alternant` at every lift. A mark of $\delta$ gives an even signed move from its frame coordinates to $a$. By [`Chamber.quotient_act`](ProductRealParityAction.md), its permutation signs cancel and its inversions preserve the parity coset. This proves `classSum_eq_of_rotationLift`. Existence of a lift gives membership of the displayed value. Finally `classSum_eq_of_rotationLifts` chooses an oriented exponent using `OrientedSpectrum.exists_exponent`, so equality for two lifts in the orbit requires no prescribed exponent.

The calculation concerns these oriented classes and the frame map. It does not identify them with a normalized Langlands packet.
