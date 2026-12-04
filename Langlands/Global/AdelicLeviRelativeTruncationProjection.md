# Projection of the mixed truncated pairing on a parabolic quotient

`ArthurTruncation.integral_weight_mul_relativeTruncation_conj_eq` compares
the mixed and doubly truncated pairings on \(R(F)\backslash G(\mathbb A)\).
The weight is measurable and left invariant under \(R(F)\), the adelic
radical of \(R\), and the norm-one Levi subgroup. The theorem assumes
absolute integrability of both weighted pairings and the projection
identity on each norm-one Levi fibre.

The proof uses `StandardParabolicFamily.integrable_and_integral_mul_conj_constantTerm`
to replace the untruncated form by its constant term along \(R\). Iwasawa
integration then expresses both integrals on the full rational Levi
quotient with an inverse modulus factor. In the split-component and
norm-one coordinates, that factor and the weight are constant on each
norm-one fibre. The assumed projection identity gives equality there.
`PositiveRealTorus.integral_prod_rationalQuotient_eq_of_fibres` lifts this
equality to the full integrals.

This is the weighted form of the mixed pairing step in E. Lapid,
*On Arthur's asymptotic inner product formula of truncated Eisenstein
series*, §5.2, printed p.320. The norm-one projection used in that step
is the relative form of J. Arthur, *An introduction to the trace
formula*, Proposition 13.1 and the remark following its proof,
printed pp.68–69.

The theorem `exists_relativeTruncation_constantTerm_projectionPairing`
supplies the fibre equality for automorphic forms on the quotient for \(Q\).
`constantTermAutomorphy` makes the two constant terms automorphic on the
quotient for \(R\). The norm-one projection theorem applies there with the
fixed Haar measure. Transitivity of constant terms identifies the two
relative truncations with the corresponding truncations of the original
forms. The truncation threshold is the one from
`relativeTruncationProjectionPairing`.
