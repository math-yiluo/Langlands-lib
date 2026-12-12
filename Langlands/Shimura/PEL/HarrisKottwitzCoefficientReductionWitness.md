# Prime Tate monodromy and good reduction

`pointPrecompositionAut_pow` identifies the loop on the finite étale fibre functor induced by a power of a field automorphism. It follows by evaluating both sides on each finite étale lift and composing the maps of field spectra.

`rationalGoodReductionIntertwiner` transports inverse rational prime Tate monodromy by base change on both sides of an isomorphism with the generic fibre of a good abelian model. The isomorphism is taken over the field through which the geometric generic point factors. Strict local specialization then intertwines the transported operator with the given power of Frobenius on the abelian scheme over the finite field.

`tateFrobeniusPowerComparison_of_goodReduction` packages this equivalence when both exponents are positive and the corresponding powers of the residue cardinalities agree.

These comparisons supply the specialization step in applying the Weil theorem to the Tate module of a PEL representative, as in Kottwitz, *Points on some Shimura varieties over finite fields*, §16.
