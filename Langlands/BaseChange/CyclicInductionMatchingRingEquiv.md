# Change of fields for cyclic induction matching

Henniart–Herb, *Automorphic Induction for GL(n) (over Local Nonarchimedean
Fields)* (1995), §§3.1–3.3 and §3.6, printed pp. 139–141, define the
restriction-of-scalars embedding, the two parts of the transfer factor,
and matching for the resulting weighted orbital integrals. The proposition
`CyclicInductionMatchingRingEquivStatement` gives the pullback of that matching
along compatible bicontinuous field isomorphisms \(F \simeq F'\) and
\(E \simeq E'\). The basis, the algebra automorphism, and the scalar in the
transfer factor on \(E'\) correspond to the data on \(E\). The character
on \(F'\) pulls back along the isomorphism of unit groups. The matching
on the primed groups uses the pushforwards of the measures on the
unprimed groups.

The transported basis applies the base field isomorphism to each coordinate
of the original basis. The restriction embeddings commute with entrywise
transport, as follows by comparing their multiplication matrices in those
bases. The Weyl discriminants and the field norm commute with the field
isomorphisms. The normalized absolute values agree because the isomorphism
identifies the change of additive Haar measure under multiplication by
corresponding field elements. The characteristic polynomial resultants and
the equations specifying the unit in the second part of the transfer factor
also transport. The determinant commutes with the entrywise isomorphism,
so `cyclicInductionMatchingTransport` gives the matching for the pulled-back
test functions. The absolute-value identity is recorded as
`residueNormalizedAbsoluteValue_ringEquiv`.
