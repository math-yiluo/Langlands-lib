# Matrix groups without normal unipotent subgroups have reductive Lie algebras

The module `Langlands.Group.MatrixGroupCentralRadical` proves `hasCentralRadical`. Let `G` be
a connected polynomially defined subgroup of `GL_n(ℂ)` whose only normal subgroup consisting of
unipotent matrices (`y - 1` nilpotent) is the trivial one. Then the radical of the complex Lie
algebra `lieAlgebra G hG` (from `Langlands.Group.MatrixGroupLieAlgebra`) equals its center:
`HasCentralRadical ℂ (lieAlgebra G hG)`. This is the Lie algebra form of the classical fact that
the Lie algebra of a connected reductive group in characteristic zero is reductive. Its
hypothesis is the "no nontrivial normal unipotent subgroup" form of reductivity used in
`Langlands.Group.MatrixTorusFixingInnerStatement`.

## Proof

Write `𝔤` for the Lie algebra and `I = ⁅𝔤, rad 𝔤⁆`.

1. The Lie algebra acts on `ℂⁿ` by matrix multiplication (`toEndHom`). By
   `Langlands.Algebra.isNilpotent_toEnd_of_mem_lie_radical`, every element of `I` acts by a
   nilpotent matrix (`isNilpotent_toLin'_of_mem_bracket_radical`). This is the standard
   consequence of Lie's theorem for a finite-dimensional representation in characteristic zero.
2. The image `A` of `I` in `End(ℂⁿ)` is a Lie subalgebra of nilpotent endomorphisms that is
   normalized by the image of `𝔤`. `Langlands.Algebra.exists_stable_flag_of_isNilpotent` gives a
   descending flag `F 0 = ⊤ ⊇ F 1 ⊇ … ⊇ F m = ⊥`. Each element of `A` maps every step into the
   next (`Lowers`), and each element of `𝔤` preserves every step.
3. Every element of `𝔤` preserves the flag, so its exponential does too
   (`exp_mem_of_pow_mem` applied to the subspace `preservesSubmodule F`). The subgroup `K` of
   invertible matrices preserving the flag (with their inverses) therefore contains all these
   exponentials. Since `G` is connected, `le_of_forall_expUnit_mem` gives `G ≤ K`.
4. Let `U` be the subgroup of elements `u ∈ G` such that `u - 1` and `u⁻¹ - 1` both lower the
   flag (`sub_one_lowers_mul`, `preserves_of_sub_one_lowers`). It is normal in `G`, because
   conjugation by an element of `G` preserves the flag. Its elements are unipotent, because
   `(u - 1)^m` kills `F 0 = ℂⁿ` (`pow_sub_one_mulVec_mem`). By hypothesis, `U` is trivial.
5. For `x ∈ I`, every positive power of `x` lowers the flag, so `exp x - 1` lowers it
   (`exp_sub_one_mem_of_pow_mem` applied to `lowersSubmodule F`). Hence `exp x ∈ U`, so
   `exp x = 1`. Applying this to `t x` for all real `t` and differentiating at `t = 0` gives
   `x = 0`.
6. So `⁅𝔤, rad 𝔤⁆ = 0`, that is, the radical is contained in the center. Mathlib's
   `LieAlgebra.hasCentralRadical_of_radical_le` concludes.
