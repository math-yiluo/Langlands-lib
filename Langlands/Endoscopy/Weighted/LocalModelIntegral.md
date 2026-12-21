# Integral normalization of both local pinnings

`LocalLevi.exists_integral` supplies the two primitivity conditions of
`LocalLevi.Integral` once the common torus extends as required there. Its
remaining hypotheses are a `LocalLevi` and quasi-splitness of both groups.
The result is the existential conclusion of `LocalModelStatement`.

The first parabolic chart factors the Levi inclusion as two closed
immersions. Its underlying map is therefore a monomorphism. The differential
on geometric Lie kernels is injective by `Lie.targetMapLinear_injective` and
commutes with Galois by `lieKernelMap_target`.

Apply `LocalModel.primitivePinning` to the identity on the ambient Lie algebra
and to this differential for the Levi. Both applications use the same smooth
ambient model. The resulting trivializations leave the two tori, root data,
ordinary actions and lattice identifications unchanged. Reuse the parabolic
charts and integral torus, and combine the new Galois compatibility proofs
with the original character-action equations. The two primitive-vector
conclusions give precisely the remaining fields of `LocalLevi.Integral`.
