# Normalized self-intertwiners from their uniform normalization

This module derives the four statements on normalized self-intertwiners of unitary unramified
principal series,

- `UnramifiedNormalizedSelfIntertwinerExistence`
  ([UnramifiedNormalizedIntertwinerExistence](UnramifiedNormalizedIntertwinerExistence.md)),
- `UnramifiedNormalizedSelfIntertwinerProduct`
  ([UnramifiedNormalizedIntertwinerProduct](UnramifiedNormalizedIntertwinerProduct.md)),
- `UnramifiedUnitaryCommutingAlgebraSpan`
  ([UnramifiedCommutingAlgebraSpan](UnramifiedCommutingAlgebraSpan.md)),
- `UnramifiedRankOneScalarTest` ([UnramifiedRankOneScalarTest](UnramifiedRankOneScalarTest.md)),

from the Iwasawa decomposition `UnramifiedBorelIwasawaDecomposition`
([UnramifiedBorelIwasawa](UnramifiedBorelIwasawa.md)) and the corresponding statements for
self-intertwiners normalized along every admissible deformation:
`UnramifiedUniformSelfIntertwinerExistence`
([UnramifiedUniformIntertwinerContinuation](UnramifiedUniformIntertwinerContinuation.md)),
`UnramifiedUniformSelfIntertwinerCocycle`
([UnramifiedUniformIntertwinerCocycle](UnramifiedUniformIntertwinerCocycle.md)),
`UnramifiedUniformCommutingAlgebraSpan`
([UnramifiedUniformCommutingAlgebraSpan](UnramifiedUniformCommutingAlgebraSpan.md)) and
`UnramifiedUniformRankOneScalarTest`
([UnramifiedUniformRankOneScalarTest](UnramifiedUniformRankOneScalarTest.md)). The theorems take
these statements as hypotheses; the module proves none of them.

## The point of the reduction

`IsNormalizedSelfIntertwiner R χ w A` asks for a limit along *one* representative, *one*
radial deformation and *one* family of vectors, so by itself it does not single out \(A\).
The four target statements quantify over every such \(A\). The literature (Keys, *Reducibility
of unramified unitary principal series and class-1 representations*, Math. Ann. 260 (1982),
§2, printed p. 398) speaks of the normalized operator \(\mathcal A(w,\lambda)\), the value of
an analytic continuation, which is the limit along every approach. The bridge is uniqueness.

## Proofs

- `principalSeries_eq_of_eval_level`: if every \(g\in G\) is a product \(p\kappa\) with
  \(p\in P\) and \(\kappa\in K\), two vectors of \(I(\chi)\) with the same values on \(K\) are
  equal. The covariance law `normalizedInductionFunctor_covariant_P` writes \(f(p\kappa)\) as
  the same scalar multiple of \(f(\kappa)\) for both vectors, and a vector is determined by its
  underlying function.
- `eq_of_isNormalizedSelfIntertwiner_of_isUniformly`: let \(A\) be normalized along the data
  \((n,\nu,f_s)\) and let \(A'\) be normalized along every admissible deformation. Applying the
  second property to the same data gives a second limit of the same function of \(s\) as
  \(s\to0^+\). Limits in \(\mathbb C\) are unique, so \((Af)(k)=(A'f)(k)\) for all \(k\in K\).
  Under \(G=PK\) the previous lemma gives \(Af=A'f\).
- `isUniformlyNormalized_of_isNormalized`: under \(G=PK\) and
  `UnramifiedUniformSelfIntertwinerExistence`, every normalized self-intertwiner for an
  element of the stabilizer of a unitary character equals the uniformly normalized one, so it
  is itself uniformly normalized.
- `mul_mem_stabilizer`: the stabilizer is closed under products, since \(w\) acts on characters
  through the homomorphism `torusAction`.
- `unramifiedNormalizedSelfIntertwinerExistence_of_uniform`: a uniformly normalized
  self-intertwiner is normalized.
- `unramifiedNormalizedSelfIntertwinerProduct_of_uniform`: the three given normalized
  self-intertwiners for \(w\), \(v\) and \(wv\) are uniformly normalized, and the cocycle
  relation gives \(A''=A\circ A'\), so the multiplier is \(1\).
- `unramifiedUnitaryCommutingAlgebraSpan_of_uniform` and
  `unramifiedRankOneScalarTest_of_uniform`: the given operators are uniformly normalized, and
  the corresponding statements for uniformly normalized operators apply to them.
