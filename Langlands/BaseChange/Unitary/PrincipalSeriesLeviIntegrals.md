# Restriction of spherical integrals to Levi subgroups

Suppose a Borel embedding identifies the tori and their levels. Write
$r=\delta_G^{1/2}/\delta_L^{1/2}$ on the common torus, with the moduli
taken for the two Borels. `BorelEmbedding.liftCharacter` takes an
unramified character $\chi$ of the Levi torus to the character given on
that torus by $\chi r^{-1}$. Both half moduli are trivial on the torus
level. The lift is therefore unramified and its spherical character
restricts to $\delta_L^{1/2}\chi$.

Given Iwasawa decompositions for both groups, use the unipotent, torus
and level parts of the Levi decomposition of a point in the ambient
group. This proves equality of the normalized spherical functions at that
point. If the ratio is invariant under the Levi Weyl group, lifting also
commutes with translation by corresponding representatives. Consequently
a measure-preserving identification of their intertwining radicals over
the embedding transfers both integrability and the value of the spherical
integral, with the same scalar.

For the standard Levi in the similitude group, `standardLeviPrincipalSeriesBorel_isIwasawa`
in [SimilitudeCyclicGrading](SimilitudeCyclicGrading.md) applies
`isIwasawa_restrict` using `exists_mul_mem_B_of_mem_standardLevi`.
`levi_hasSphericalIntegral` then specializes the transfer to block-preserving
permutations using `standardLevi_halfModulusRatio_torusAction` from
`SimilitudeLeviDecomposition` and the Haar comparison in
`PrincipalSeriesLeviProducts`.
