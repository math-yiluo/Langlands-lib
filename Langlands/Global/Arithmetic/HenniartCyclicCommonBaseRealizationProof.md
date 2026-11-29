# Simultaneous CM common base realization

The module
`Langlands/Global/Arithmetic/HenniartCyclicCommonBaseRealizationProof.lean`
proves `Langlands.Global.HenniartCyclicCommonBaseRealizationStatement.{uK}`
as the theorem `Langlands.Global.henniartCyclicCommonBaseRealization`, for an
arbitrary universe `uK` of the local fields. It adds no hypotheses or axioms;
the inspected axioms are `propext`, `Classical.choice` and `Quot.sound`.

It uses the common-base construction from Henniart (2000), §3.3, and the
paired-place construction described in `HenniartCommonBaseRealizationProof`.

## One local Galois model

The private lemma `exists_commonLocalGaloisExtension` embeds both local
normal closures into the algebraic closure of the lower field. For the upper
normal closure it uses the inverse of `extensionClosureEquiv`, which respects
the lower field by `extensionFieldEmbedding_comp`. The compositum of the
images is finite over the lower field. The theorem `exists_galois_extension`
embeds it in a finite Galois extension \(\Omega/\mathbf Q_p\). The two local
embeddings into \(\Omega\) form a scalar tower with the embedding of the
cyclic step.

## The two CM fields

Inside `cmModel p Ω`, the preimages of the local fields give the number
fields \(F\) (`modelField`) and \(E\) (`topModel`). Complex conjugation
preserves each preimage, and each contains the chosen square root of a
negative rational number. The private lemma `isCMField_cmModelField`
applies `isCMField_of_sq_neg` to give the two CM structures. The lemma
`isGalois_topModel` makes \(E/F\) Galois, and `finrank_topModel` identifies
its degree with the local degree.

## Places and completions

The embeddings into the local fields are dense. The places cut out by their
spectral norms (`densePrime`) admit completion isomorphisms extending the
embeddings (`exists_densePrime_completion`). Norm preservation gives the
relation of lying over (`liesOver_densePrime`). The Galois comparison
`exists_galoisEquiv` transports the action of \(\mathrm{Gal}(E/F)\) to
automorphisms of the upper local field, which preserve its norm; by
`prime_unique_of_norm_invariant` the place of \(E\) above the place of \(F\)
is unique. The rational prime \(p\) belongs to both place ideals because its
norm is \(p^{-1}\), so both residue primes are \(p\) (the private lemma
`residuePrime_of_norm`). The completion square commutes by continuity and
agreement on \(F\) (`completionMap_comm`).

## The paired-place families

For each subextension of either bound, `pairedPlaceConfiguration_of_le`
gives the paired-place data over the corresponding CM preimage; the private
lemma `hasCommonBaseConfigurations_cmModelField` packages this as
`Harris.HasCommonBaseConfigurations`. The upper embedding used in the tower
and the upper embedding used for the paired places agree after composition
into \(\Omega\). The description by spectral norms identifies the place of
each configuration with the corresponding distinguished place, and both
completion maps extend the same number-field embedding.
