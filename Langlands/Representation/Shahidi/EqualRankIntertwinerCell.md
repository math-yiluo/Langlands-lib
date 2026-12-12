# The equal-rank intertwiner on the lower open cell

The change of variables in Shahidi’s equal-rank Fourier calculation uses the parabolic times opposite-radical chart for the exchanged section. `equalRankExchangeParabolic` is the parabolic factor for the unsigned permutation representative and an invertible integration coordinate \(g\). Its diagonal blocks are \(-g^{-1}\) and \(g\), and the lower coordinate changes from \(Y\) to \(Y+g^{-1}\).

The Lean proof multiplies the four matrix blocks in the coordinates of `EqualBlockCell`. For the converse, a left diagonal sign changes the unsigned permutation to the signed representative. Right translation back by the lower radical reduces to the criterion that the bottom-right block of a parabolic times lower-radical product is invertible.

The lower-radical chart is the one used in F. Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for GL(n)*, Amer. J. Math. 106 (1984), pp. 78 and 82–83.
