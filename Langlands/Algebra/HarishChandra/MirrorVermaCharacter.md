# Central characters on mirror Verma quotients

The mirror Verma ideal at weight $ν$ in chamber $X$ is a right ideal. Its central character is the ordinary highest-weight character at $ν$ in the opposite chamber. This identifies the shift needed for right actions on linear functionals, including the transpose actions on Jacquet modules.

To compare the two scalars, `sub_mem_vermaIdeal_opposite` takes the coefficient of the highest-weight vector in the PBW basis of the ordinary Verma module from `CartanVermaModule`. This coefficient transforms by $ν$ under the transposed Cartan operators. Every basis vector has weight with real part at most that of $ν$ on the chamber element. A negative root vector lowers the real part strictly, so its image has zero highest-weight coefficient. The commutator calculation proving this last fact is `transpose_kill_negative`. Thus the coefficient kills images of the opposite mirror ideal by `mirrorVerma_vanish`. Evaluating on the highest-weight vector identifies the mirror scalar with the ordinary one from `CartanVermaCenter`.

Pairing opposite roots gives $ρ_{-X}=-ρ_X$. Therefore the mirror scalar at $ν$ equals `highestWeightParameterCharacter` at $ν-ρ_X$. The theorem `transpose_eigen_center` applies this formula to a functional on any enveloping-algebra module satisfying the same Cartan and root relations.
