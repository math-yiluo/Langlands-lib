# Determinant powers for real segment coefficients

`realSegmentFlagLines` constructs lines for the two-block, mixed three-block and paired four-block parabolics used in the real translation calculation of Mœglin–Waldspurger, §I.7. The powers are derived from the differences of opposite complex diagonal entries. The result concerns the input coefficients alone. It does not identify their induced modules.

For discrete parameters $t,u$, take the integers $T=2t$ and $U=2u$. Write $m$ for the exterior shift and $a$ for $m$ when both strings shift and zero otherwise. The compact powers, in decreasing grade order, are

| Block sizes | Powers |
| --- | --- |
| $r,r$ | $0,T+2m-r$ |
| $r,s,r$ | $0,\varepsilon,T+2m-r-s$ |
| $r,s,s,r$ | $0,0,U+2a-s,T+2m-r-2s$ |

The middle power $\varepsilon$ is an arbitrary integer. The tangent calculation leaves the sign on this block free. The complex trace actions are given by `SingleTranslation.diagonal`, `MixedTranslation.diagonal` and `PairTranslation.diagonal` at the supplied complex endpoints. In each case `RealFlagLine` includes the parabolic, the matrix description of its projection, and a one-dimensional pair module with these two actions.

On each flag the list of grades is injective and reversing the list negates it. The pairing negates the grade, so it reverses the block index. Subtracting the displayed powers from the complex diagonal gives the same value on opposite blocks, as checked by finite case analysis and ring arithmetic. `realFlagCoefficient_exists` then supplies the lines. The three individual `flagLine` theorems use only the required integrality equalities.
