# The common multiplier chart on the CM completions

`RelativeCM.chart` constructs a `SimilitudeChartDatum` over the rational completion for a CM extension $K/E$, a prime unramified in $K$, and a Frobenius extension of degree $l$. This realizes the family of local factors used in the product comparison of Clozel §6.1, pp. 282–285.

For each place $v$ of $E$ above the prime, choose a place above $v$ in $K$. Multiplicativity of the ramification index gives unramifiedness at $v$. Both $E_v$ and the coefficient fields $K_w$ thus have inertia-fixed geometric evaluations. The two maps from the rational completion into $K_w$, directly and through $E_v$, agree by continuity and density of the rationals. This is the completion tower argument of `ClassFieldTheory.Global.CompletionTower`.

`factor` applies the relative datum construction to these completed fields. All factors use the same cyclic algebra and degree. The scalar tensor equivalence preserves the left scalar map by linearity over $E_v$, and `relativeGenerator_tmul` gives equivariance for the common generator.
