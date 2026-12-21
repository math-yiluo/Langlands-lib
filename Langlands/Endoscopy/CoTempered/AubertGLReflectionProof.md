# Proof of reflection for a real GL twist

`AubertLevi.glReflection` proves `GLReflectionStatement`, the GL calculation in
the use of AGIKMS Lemma C.2.3 in Lemma 7.2.3 (arXiv:2410.13504v3).

`detTwist_cuspidal` turns the linear equivalence in `IsDetTwist` into a
representation equivalence from the twist by the real power character. The
character has open kernel because the determinant norm does, and the kernel
contains the kernel of the determinant. Thus `isSupercuspidal_twist_iff` and
`isIrreducible_twist_iff` give supercuspidality and irreducibility of $\rho$.

Pullback along inverse transpose and then along field transport preserves
both properties for $\rho$ and $\rho_0$. The same positive definite invariant
form witnesses unitarizability after pullback. `norm_dualAction` applies
`LocalFieldData.determinantNorm_inverseTranspose`, functoriality of the
determinant and `BaseChange.normalizedAbsUnits_map_ringEquiv`. Consequently the
linear equivalence in `IsDetTwist` still works after pullback, with the real
power changed from $x^s$ to $(x^{-1})^s=x^{-s}$ for $x=|\det g|_E$.

Finally, apply `AllFieldBZ.Parabolic.nonempty_inverseTranspose_contragredient`
to the irreducible admissible $\rho$. Pulling that equivalence back by entrywise
field transport gives the equivalence with the conjugate smooth dual.
