# Proof of `UnitsGenericIsoStatement`

The module `Langlands.Ngo.LinearSpringer.UnitsGenericIsoProof` proves
`unitsGenericIso : UnitsGenericIsoStatement` (module
`Langlands.Ngo.LinearSpringer.UnitsGenericIsoStatement`). Let \(k\) be any field
and \(P\) a monic polynomial of positive degree over \(k[[t]]\) with separable
generic fibre. Write \(B=k[[t]][x]/(P)\) and \(B^\flat\) for its normalization.
For any finite bases of these algebras over \(k[[t]]\), the inclusion induces
a homomorphism \(J\to J^\flat\) of unit group schemes that becomes an
isomorphism after base change to \(k((t))\). This is the
case \(\mathfrak{gl}_n\) of the fact that \(J_a\to J_a^\flat\) induces the
identity on generic fibres, Ngô, *Le lemme fondamental pour les algèbres de
Lie*, Publ. Math. IHÉS **111** (2010), opening of §3.8 (printed p. 48),
in the unit group description of §3.6 (printed pp. 45–46)
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The proof concerns the specified map of unit group schemes. It does not
require the universal property of a Néron model.

## Proof

The proof is `isIso_baseChange_unitsMap` of
`Langlands.Ngo.LinearSpringer.UnitsGenericIso`, applied to the published
proofs `spectralOrder` (module `Langlands.Ngo.LinearSpringer.SpectralOrderProof`)
and `spectralNormalization` (module
`Langlands.Ngo.LinearSpringer.SpectralNormalizationProof`).

Flatness of \(k((t))\) over \(k[[t]]\) preserves injectivity of the inclusion
\(B\to B^\flat\). The conductor lemma `exists_conductor` gives an exponent
\(N\) with \(t^N B^\flat\subseteq B\). Since \(t^N\) becomes a unit, the
inclusion becomes surjective as well. The base change isomorphisms for unit
group schemes identify the given map over \(k((t))\) with the map on units
induced by this algebra isomorphism. The inverse algebra map therefore gives
an inverse on unit group schemes.
