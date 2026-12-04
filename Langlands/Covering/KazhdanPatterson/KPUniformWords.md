# Block-permutation conjugates of a representation of the uniform covered Levi

Let `σ` be a central cover of `GL_{md}(F)` by `μ_n(F)`, and let `M̃_I` be the
covered standard Levi of the uniform shape with `m` blocks of size `d`. For a
permutation `e` of the `m` blocks, `kpUniformPermutationLift` is the canonical
lift of the corresponding block permutation matrix, and it normalizes `M̃_I`.

`kpUniformWord A e` is the conjugate of a smooth representation `A` of `M̃_I` by
this lift (`conjugationFunctor`). On the Jacquet modules of a uniform cuspidal
induction it is the graded piece indexed by the block ordering `e`.

`kpUniformPermutationLift_mul_mem` states that the lift of `s`, composed with
the lift of `e`, lies in the coset of the lift of `e * s` modulo the uniform
Levi. The block index of the image of a point under the block permutation of
`e` is `e⁻¹` applied to its block index, so the two permutation matrices
differ by a block-preserving permutation (`permutation_mem_levi_iff`).
`conjugationObjIsoOfCoset` compares conjugation by two elements of the same
right coset of a subgroup through the inner isomorphism
`conjugationFunctorInnerIso`. Together with
`conjugationFunctorCompIsoApp` they give `kpAdjacentSwappedWordIso`: the
transposed word at the adjacent pair `k, k + 1` of `kpUniformWord A e`
(`kpAdjacentSwappedWord`) is isomorphic to `kpUniformWord A (e * s_k)`, where
`s_k = adjacentSwap k hk`. `kpUniformWordOneIso` identifies the word of the
identity with `A`, because the lift of the identity lies in the Levi.

`kpUniformWord_isIrreducible` transports irreducibility.
`kpUniformWord_isKPStandardCuspidal` shows that every word of a cuspidal
representation is cuspidal. Each word is a graded piece of the self-Jacquet
filtration of the uniform cuspidal induction
(`kpUniformSelfJacquetFullFiltration`), hence a subquotient of that Jacquet
module. By exactness and transitivity, its Jacquet module along a proper
standard Levi `M̃_R` of `M̃_I` is a subquotient of the Jacquet module of the
induction along `M̃_R`. A nonzero subquotient there would force `I ⊆ R` by the
uniform detection result `kpUniformJacquet_detects_nontrivial`, contradicting
`R ⊂ I`.
