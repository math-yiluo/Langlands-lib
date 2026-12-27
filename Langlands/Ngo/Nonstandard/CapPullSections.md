# Pulling back a pair of sections

The local cap construction of Ngô, §§7.4.6–7.4.9 and Proposition 7.7.4, motivates the following compatibility on the small pro-étale site. For $g:Y\to X$, `capSections.pullUnit` takes the underlying sheaf of a condensed coefficient module to the direct image of the underlying sheaf of its pullback. It uses the unit of the sheaf adjunction followed by extension of scalars. `pullSection` evaluates this map on a pro-étale neighbourhood $U$ of $X$, with target the sections over its base change to $Y$.

`pullSection_tensor` compares two ways of using sections of $T$ and $M$ over $U$. Taking the elementary tensor and pulling it back agrees with pulling back both sections, taking their elementary tensor and applying the tensor comparison for module pullback. The identity is an equality of maps from the tensor product of the two abelian groups of sections.

The proof first compares the projections to the relative tensor products under extension of scalars, using the oplax tensor comparison of sheaf pullback and the inverse relation for the two module tensor comparisons. The monoidal adjunction transports this equality to one of sheaf maps on $X$. Evaluating after the presheaf tensor comparison gives the claim because the direct image tensor comparison on $U$ uses the base-changed neighbourhood.
