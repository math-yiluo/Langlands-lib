# Reduction of the ordinary comparison to one matching pair

`Langlands.Ngo.ordinaryNormalization` proves `OrdinaryNormalizationStatement`, the criterion for the normalization of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.11, pp. 21–22.

For a Lie orbit, `kappaLieIntegral_smul` distributes a nonnegative real scalar $b$ over the finite sum of rational classes. The representatives in the normalized families are independent of the centralizer measure, so the transporter weights coincide. If $dt'=b\,dt$, the result `ReductiveLieOrbit.class_measure_smul` identifies $b$ times each quotient measure for $dt'$ with its counterpart for $dt$. Moving the scalar into the integral therefore gives $b\,O^\chi(dt')=O^\chi(dt)$.

`OrdinaryPair.existsUnique_matching` uses `TorsorDatum.IsTransfer.existsUnique_torusIso` with `cameralTwistedFixed` and `cameralTwistedTransfer`. The induced homomorphism on rational points is a topological group isomorphism by continuity of postcomposition in both directions. Its pushforward preserves the Haar property. Uniqueness of the matching isomorphism forces the matching measure.

Take two matching pairs $(dt,du)$ and $(dt',du')$. Haar uniqueness gives $dt'=b\,dt$ for a strictly positive $b$. The common pushforward gives $du'=b\,du$. Thus the κ-weighted scaling formula and `ReductiveLieOrbit.orbital_smul` for the stable integral give the same factor on both sides, which cancels.

Finally `ordinaryResultant` provides a frame and a half of the complementary roots to specialize the full comparison, and identifies the order for every such choice with `P.exponent` in the reverse direction. This leaves precisely the comparison at the fixed pair with the same quantification over characters.
