# One compact subgroup for rational flags

The compact realizations in the diagram of AGIKMS, Theorem 6.5.1,
Steps 1 and 2, require compatible models of induction for different
parabolics. `Mixed.FlagCompact` stores a compact open subgroup $K$
and the point product equalities for all algebraic parabolics of
the ambient group. Given connected reductivity and any one root
presentation, `exists_of_presentation` uses that presentation's
maximal split torus and generic cocharacter in
`jointSpecialCompactBasisExistence`. The special compact subgroup at
the resulting vertex satisfies all the required products.
`FlagCompact.choose` fixes such a subgroup. `iwasawa` reads off
$G(F)=P(F)K$ for any root presentation, so the reference flag can
be kept fixed while the other flags vary.

The defining cocharacter of a presentation realizes the parabolic,
Levi and any supplied geometric unipotent radical by its dynamic
parabolic, centralizer and identity-limit subgroup. `split` obtains
the semidirect decomposition on points using these three equalities.
`parabolic_closed`, `radical_closed` and `projection` follow from
closedness of the dynamic subgroups and continuity of the dynamic
limit projection. Transport to the specified subgroups in `projection`
uses proof irrelevance for the semidirect decomposition.

`FlagCompact.series` now forms the normalized point series with the
presentation's own `radicalHom`, the indicated rational characters
and the given smooth representation of the Levi point subgroup.
`series_parabolic`, `series_levi`, `series_radical` and `series_twist`
identify these groups and the exponential of the integer valuation
pairing. The radical agrees with the point image of every geometric
radical of this parabolic. The construction still requires the root
presentations and the inducing representations and makes no claim
about the regularity of intertwining operators.
