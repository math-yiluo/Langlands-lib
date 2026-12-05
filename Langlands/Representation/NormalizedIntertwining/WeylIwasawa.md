# Iwasawa factorizations for block Weyl exchange

The equivalence `permutedLeviEquiv` reorders the dependent family of
general linear groups in a block Levi. Conjugation by the Weyl
representative carries the embedded Levi onto the embedded permuted Levi.
The signs cancel on each diagonal block, and surjectivity follows from
the inverse reindexing. The shared Levi therefore normalizes the radical
transported back from the permuted parabolic.

Every element of the ambient group is a product \(muk\), where \(m\) lies
in the Levi, \(u\) lies in the standard unipotent radical, and \(k\) lies in
the maximal compact subgroup. A product \(mu\) lies in the maximal
compact exactly when both factors do. The same statements hold with
the radical transported back from the permuted parabolic. Conjugating
by the Weyl representative preserves the maximal compact because the
representative belongs to it.

## Provenance

The standard factorization composes `exists_parabolic_mul_integralGL`
with `parabolicProductEquiv` from
`Langlands.BaseChange.TwistedVanDijk.Groups`. The splitting of integral
membership uses `leviEmbedding_mul_mem_integralGL_iff` and
`leviEmbedding_mem_integralGL_iff` from the same module. The proofs for
the transported radical apply these results to the permuted shape,
using the explicit Levi conjugation identity in
`Langlands.Representation.NormalizedIntertwining.WeylRepresentativeGeometry`.
