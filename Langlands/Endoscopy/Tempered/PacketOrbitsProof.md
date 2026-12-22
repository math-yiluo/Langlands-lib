# From pure packet values to the full target distribution

The theorem `Langlands.Endoscopy.Tempered.packetOrbits` proves `Langlands.Endoscopy.Tempered.PacketOrbitsStatement`. It unpacks `TablePlace.PacketRows` and supplies every hypothesis of `Langlands.Endoscopy.Tempered.projectedOrbits` (the proof of `ProjectedOrbitsStatement` in `Langlands.Endoscopy.Tempered.ProjectedOrbitsProof`): the target distribution on all smooth tests, the pure and connected matching laws, and the two `CovariantOrbits` conditions. That theorem then gives a single source test map with `SourceAt` and `ProjectedAt` at multiplier one.

## Pure tensors determine the distribution

Write $E_\delta$ for `pairExtension` from the ordered connected subgroup in the target chart $\delta$ and $R_\delta$ for `pairRestriction` in this chart. For a smooth test $t$ on the target, expand $E_\delta t$ on the full product of the two packet groups into a finite sum of tensors $\sum_i x_i\otimes y_i$ by `SchwartzBruhat.exists_tensor_expansion`. In each factor restrict $x_i$ and $y_i$ to the identity subgroup and extend back by zero. This keeps their values on that subgroup, and $E_\delta t$ restricts to $t$ on the ordered subgroup, so the resulting pairs $p_i$ of connected packet tests satisfy
\[
 t=\sum_i R_\delta(\mathrm{productTest}(p_i)).
\]
By `PacketRows` the linear functional $L$ that agrees with the target distribution takes the value `P.pair.value` $p_i$ on each summand. On the other hand `pairExtension_restriction` recovers each product from its restriction, since the product vanishes off the ordered subgroup, and `TablePlace.productForm_test` identifies `P.productForm` of it with the same value. By linearity of $L$ and of `P.productForm`,
\[
 T.\mathrm{distribution}\,(t)=L(t)=\mathrm{productForm}(E_\delta t)
\]
for every smooth test $t$, which is the distribution hypothesis of `ProjectedOrbitsStatement`.

## One matching law

Given a pure match `P.pair.Matches (P.extend f) p`, put $s=R_\beta(\mathrm{productTest}(p))$. Since the product vanishes off the ordered subgroup, $E_\beta s$ is exactly the tensor in the definition of `P.pair.Matches`, so $f$ and $s$ satisfy `chartMatches`. The raw orbital law for `chartMatches` in `PacketRows` therefore gives the pure orbital equality. The same law, composed with the given implication from `matchTest` to `chartMatches`, gives the connected orbital equality for `matchTest`.

## The two outer actions

Each target automorphism `productAut V₁.c (.refl _)` and `productAut (.refl _) V₂.c` acts in one factor by the involution of the corresponding packet chart, so it is involutive and equal to its inverse. The theorem `QuotientIntegration.measurePreserving_of_iterate` of `Langlands.Analysis.Local.PeriodicQuotientAutomorphism`, applied at exponent two, shows that it preserves the regular Haar measure `X₁.μ.prod X₂.μ`. Each source action $a_1,a_2$ is either $C=P.c$, whose inverse preserves the Haar measure by hypothesis, or the identity. Together with the changes of orbital coordinates in `PacketRows` this gives both `CovariantOrbits` conditions, and `projectedOrbits` yields the common realization and multiplier one.
