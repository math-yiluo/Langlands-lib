# Maps of rigid cocharacter groups

This module supplies the linear functoriality used in Kaletha, *Global
rigid inner forms*, §3.7, Theorem 3.7.3 and Corollary 3.7.4, p. 47.
A `CocharacterData.Hom` is an equivariant linear map of the larger
coefficient groups taking the inner subgroup into the inner subgroup of
the target. For a morphism of torus pairs the intended map is the one
on cocharacters of the quotient tori.

* `divisors` applies the coefficient map position by position. It
  commutes with the degree maps and preserves the condition off the
  distinguished positions. Equivariance takes each elementary difference
  to the corresponding difference of the image coefficient, preserving
  both kinds of relations. This gives `mapPlus` and its restriction
  `mapTor` to torsion, with identity and composition laws for `mapTor`.
* `mapTor_shriek` commutes with direct image for any position map
  respecting the two actions and the distinguished sets. Both composites
  agree on the single-position summands of a divisor representative.
* `mapLocal` and `mapFull` descend to the stabilizer and full augmentation
  quotients. Equivariance makes `mapLocal` commute with each transported
  term, hence with localization and its restriction to torsion. The
  maps to the full quotients commute on every coefficient representative.
* `mapFamily` applies the local torsion maps on the direct sum. The
  localization square follows componentwise. For the sum square, induction
  on the direct sum reduces to the comparison on each single component.

These results concern the linear side of the diagrams. They do not
assume a comparison to cohomology.
