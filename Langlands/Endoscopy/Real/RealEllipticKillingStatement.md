# The Killing normalization for the type D splitting calculation

Adams–Kaletha, [arXiv:2409.13375v1](https://arxiv.org/abs/2409.13375v1), proof of Lemma 5.5.1 on p. 60, use the Killing form twice. They take the toral dual of the differential of the parameter and the dual of a sum of simple coordinates for the Whittaker datum. This file works out those two operations for the signed vector axes in the real comparison of Kaletha–Mezo, [arXiv:2605.06922v1](https://arxiv.org/abs/2605.06922v1), Lemma 6.10.5, and Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1.

`EllipticKilling.algebra m` puts the commutator bracket on `EllipticDiscriminant.skew m`. In the endomorphism matrix, each entry at $(i,j)$ is the negative of the entry at $(j^*,i^*)$, where the star exchanges the paired axes. Reversing a product and exchanging the axes proves closure under the bracket.

`RealEllipticKillingStatement` states the vector trace formula for every $m\geq 0$ and all elements of this complex Lie algebra. With $N=2(m+1)$ it reads

$$
\operatorname{tr}_{\mathfrak{so}}(\operatorname{ad} X\,\operatorname{ad} Y)
  = (N-2)\operatorname{tr}_{\mathbf C^N}(XY).
$$

This is an internal matrix calculation. Its coefficient comes from restricting the double commutator to the skew part of all matrices via the projection $A\mapsto(A-JA^tJ)/2$, with $J$ exchanging the axes. In the full matrix trace, the double commutator contributes $2N\operatorname{tr}(XY)$ since $X,Y$ are traceless. Following it by $A\mapsto JA^tJ$ contributes $4\operatorname{tr}(XY)$. The file states the trace identity and uses it as a hypothesis in the following deductions.

* For `paired i j`, the difference of the two reflected matrix units, the pairing with $Y$ is $4m Y_{ji}$. On diagonal elements with signed entries $x,-x$ and $y,-y$ the form is $4m\sum_i x_i y_i$.
* Suppose $m>0$. Use the positive pinning whose simple vectors are `paired (col a) (row a)` at coroot height one. The functional sums these positive coordinates. `dual_nilpotent` gives its dual as the opposite simple sum divided by $4m$. Testing an arbitrary dual against paired matrix units proves it has grade at least $-1$ and every negative simple entry is $1/(4m)$. The reflected entry cannot give a second contribution there, since the column has strictly positive grade and the simple row has nonnegative grade.
* The toral differential is specified by real weights $w_i$ extended by zero on the last plane. `cartan_dual` constructs its diagonal dual $H$ and `CartanDual.initial` identifies the matrix of $-iH$ for any such dual. The frequencies use $w_i/(4m)$.
* For strictly decreasing positive ordinary weights, `sectionData` supplies `EllipticVector.SectionData` with constant positive scale $4m$. It assumes a section element $Z$ fixed under the given two maps and differing from the Whittaker dual by a matrix of nonnegative grade. This difference preserves the negative simple entries. The calculation does not produce a real conjugacy to the section or identify the generic representation.
