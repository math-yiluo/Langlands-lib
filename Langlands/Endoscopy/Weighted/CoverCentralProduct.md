# The central product on the prescribed models

`Langlands.GroupScheme.IntegralIsogeny.exists_torus` constructs a central torus in the generic group and an integral model for it. The generic product with the simply connected derived cover is a central isogeny. The integral product with the given extension of the covering map is an isogeny.

The relative derived group theorem supplies a closed normal reductive subgroup with semisimple geometric fibres and torus quotient. Apply `reductiveDerivedCentralIsogeny` to this subgroup and the maximal relative central torus. The result is a central isogeny over the valuation ring. Its generic fibre is again the corresponding multiplication map up to the canonical product isomorphism and the chosen generic identification of the target.

The subgroup on the generic fibre represents the derived group by the semisimple kernel and torus quotient criterion. Identify it with the specified derived group by uniqueness. Precompose in the second factor with the covering isogeny through this identification. The central product composition lemma applies because the torus is centrally embedded and the covering group is perfect by `semisimplePerfect`.

Use the relative torus itself as the model of its generic fibre. The compatibility square for the given extension identifies the generic product on the two models with the preceding central isogeny up to isomorphism. The product of the source models is reductive, so `isIsogeny_of_generic` gives the integral conclusion.
