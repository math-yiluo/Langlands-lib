# The double cover as a limit over gauges

`Langlands.Endoscopy.Cover.GaugeLimit` states Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, §2.8, Proposition 2.8.1, pp. 40–41. The evaluation convention comes from §2.2, in the model of `Cover.Torus`. The normalization on χ-data is that of Kaletha, *On L-embeddings and double covers of tori over local fields* (2026), §3.4, Theorem 3.4.3 and Definition 3.4.5, pp. 1244–1246.

## Absolute and finite coordinates

Let $K/F$ be a finite Galois normed splitting extension for $T$ and the signed set, inside a separable closure $E$ of $F$. The base field is locally compact, nontrivially normed and of characteristic zero. The map `restrictDual` precomposes with the actual extension of cocharacters from $K$ to $E$ in `GroupScheme.Torus.CocharacterFieldTransport`. In each gauge $p$, `AbsolutePushouts` requires an absolute cocycle $t_p$ with the prescribed finite coordinates after restriction, and a continuous character of the Pontryagin dual of the discrete cocycle group given by evaluation at $t_p$. The latter group is the kernel in the cocharacter presentation of the torus cover in `Cover.Torus`. `GaugeLimitStatement` asserts the existence of these data for each Tits system.

The comparison uses the Weil projections $\pi$ and $q$ to the absolute and finite Galois groups, with $q$ surjective and equal to the restriction of $\pi$. The explicit ordinary inputs are `IsArtinFamily`, `IsOrdinaryTorusLLC` in both lattice coordinates, `IsInductionCompatible` in the finite coordinates and agreement of ordinary characters under `restrictDual`. The bounded cochain lifting input `BoundedCochainLifting` is the one of `Cover.Torus` for the absolute projection. These are premises, including the compatibility of the ordinary correspondence with induction described in `GenuineCorrespondence`.

## Normalization and limit

`groupAt` is the actual pushout of the pseudo-universal torus extension along evaluation at $t_p$ with values in $\mu_2(\mathbb C)$. Write $j_p$ for `fromUniversal` and $u=(t,\lambda)$ for a point of the pseudo-universal cover. `IsGaugeTransition` requires that the transition $f_{p,r}$ preserve the central signs and torus projections and satisfy
$$
f_{p,r}(j_p(u))=\lambda(b_{r/p})\,j_r(u),
$$
where $b_{r/p}$ is the bounded pair with cocycle $t_r/t_p$ and cochain the inflation of $s_{r/p}$. Its evaluation is required to be a sign. This is the direction of the transition of covers in §2.8.

`IsComparison` specifies a topological group isomorphism $e_p$ from this pushout to the signed cover, preserving signs and projections. To fix its normalization, take any continuous χ-data with character $\theta$ and any representatives for its cochain $r_{p,\chi}$. For each bounded pair $b$ with cocycle $t_p$, the statement asks for an ordinary cocycle $z$ such that $b$'s cochain times $z$ has finite coordinate $r_{p,\chi}$ and
$$
\theta(e_p(j_p(u)))=\lambda(b)\,(Mz)(t),
$$
where $M$ is the ordinary correspondence in absolute coordinates. This writes the parameter compatibility of the comparison using the evaluation formula in `TorusCorrespondenceAt`.

`ComparisonAt` asserts uniqueness and existence of $e_p$ in every gauge and existence of the transitions with identity and composition laws. The limit `gaugeLimit` is the subgroup of compatible tuples in the product with its subspace topology. The asserted topological group isomorphism from this limit to the signed cover sends a tuple $x$ to $e_p(x_p)$ for every $p$.
