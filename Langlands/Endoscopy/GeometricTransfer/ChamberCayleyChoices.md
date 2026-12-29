# Choices on one measured Cartan

This is a normalization lemma for the ordinary connected real group
case of the wall argument in Mœglin–Waldspurger, vol. 1, I.5.2, proof
of (3), pp. 122–123. It uses the Library's invariant integral on the rho
cover. `Source.ChartedAt` asks for one positive system and one measured
`Source` over a given group element on that Cartan for which `Charted`
holds. In particular the outside chart and its linear map on each
nonempty imaginary sector must work for all test parameters.

Let $T$ and $S$ be two choices on the same Cartan with the same underlying
group element. `change_value` computes the invariant integral for $S$ as
`T.ratio S` times that for $T$, using the same function and exponential
displacement. The three nonzero factors in the ratio are

* the product of the imaginary signature and the real and complex root
  sign from `InvariantIntegralPositiveSystemTransfer`, evaluated over the
  base point. This product stays constant under exponential displacement.
* the Haar scalar for the ambient group divided by the Haar scalar for
  the Cartan, in each case comparing the measure of $S$ to that of $T$.
  The formula uses `IsCompatible.integral_haar_change`.
* the quotient of the second coordinates of the lift transferred from
  $S$ to the positive system of $T$ and the original lift of $T$. The
  transfer commutes with the exponential displacement. The two points
  have the same first coordinate, so only the lift factor in the Weyl
  denominator changes.

Regularity passes to the other positive system. Each singular positive
imaginary root for $T$ occurs with one of the two signs for $S$, since
negating the root inverts its character. Consequently each nonempty
sector for $S$ lies in a single sector for $T$. `change_charted` uses
this inclusion and absorbs the constant ratio into the scalar in the
regular value identity. `Coordinates.across_of_choices` then applies
`across_of_charted`. Given the source smoothness, Schwartz and value
hypotheses there, it suffices to have `ChartedAt` on every theta-stable
Cartan of split rank one higher containing the base element.
