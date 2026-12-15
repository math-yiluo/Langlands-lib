# Positive level tests on genuine representations

`kpAntiGenuineAverages` assembles anti-genuine compact averages for a family of local groups. Suppose the local actions have the prescribed character, distinct local actions commute, and the outside subgroup commutes with them in the representation. Assume also that a unitary archimedean action commutes with the finite action.

For a list without repetitions write $B$ for the integrated product of the averages, $R$ for the outside fixed-space projection, and $W$ for the integrated smooth compact kernel $\varphi$. The identity `kpGenuineLevelSquare` is

$$B(W^*W)R=(BWR)^*(BWR).$$

The left side uses the correlation of $\varphi$ by `integrated_correlation`. Each average is a projection by `kpAntiGenuineCompactTest_projection`, and induction using commutativity gives $B^* B=B$, hence $B^*=B$. Commuting $W^*$ past $B$ now reduces the right side to $RB(W^*W)R$. The range belongs to the outside fixed space by `kpLevelTestOperator_fixed`, so the extra left projection drops out.

`exists_kpGenuineLevel_nonzero` chooses the kernel and the subgroups so $BWR$ is nonzero on a specified nonzero outside-fixed vector. First use `exists_integrated_ne_zero` at infinity. Then choose compact averages from the end of the list backwards to preserve nonvanishing at each step. This part only needs genuineness and the individual action hypotheses.
