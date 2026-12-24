# Assembly of the gauge limit

`Langlands.Endoscopy.Cover.gaugeLimitComparison` proves `GaugeLimitStatement` using `torusCover`, `doubleCover`, `ChiParameterProof.chiParameter` and `genuineCorrespondence`. The mathematical source is Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, Proposition 2.8.1, pp. 40–41, in the coordinates described by `Cover.GaugeLimit`.

The finite Galois group is discrete. Hence `titsSystem` gives a gauge and coherence of the given Tits system. `exists_absolutePushouts` constructs its absolute realizations. For any such realization, these four theorems provide the torus correspondence, exactness of the signed cover, Weil representatives and the parameter formulas, and a continuous χ-datum with the signed correspondence. `admissibleCharacter` supplies its genuine character.

`existsUnique_comparison` gives the normalized isomorphism in every gauge. Take the transitions through the common signed cover. `isGaugeTransition` gives their evaluation formula, using `signProduct_inv` for the square of the gauge cochain. The transitions compose exactly. `comparisonLimit` sends a compatible tuple to its common image. Uniqueness of each comparison makes this formula valid for every normalized comparison, as required by `ComparisonAt`.
