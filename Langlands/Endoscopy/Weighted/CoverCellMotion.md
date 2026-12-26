# Restricting a covering action to each measured term

Waldspurger, *Le lemme fondamental pondéré pour l'endoscopie tordue*,
§4.4 and §5.4, pp. 147 and 155, uses passage to the simply connected
cover for the weights and invariance of the weighted orbital integral
under a change of class. This module gives an internal sufficient
condition for the corresponding change of variables separately on each
covering face.

`WeightedMotion.CellRestriction` specifies an automorphism of the cell
Levi inducing the given covering action on its points and Lie algebra.
The ambient Iwasawa data in `WeightedMotion` suffice to control the
heights of the cell.

* `face_height` evaluates the ordinary height at the image of a cell
  point. It uses `LeviFaceHeightData.height_face` with both the radical
  and compact factors equal to the identity, and the cell projection
  square identifies the argument in the connected centralizer.
* `height` compares two covering heights through the isometry of
  `LeviCoverHeightData`. Each regular chamber maps to a regular chamber
  of the ordinary face. Adjoining the defining face gives a chamber of
  the centralizer, where `IwasawaMap.height` applies. Injectivity of the
  isometry gives equality of the covering heights. Outside the chambers
  both height functions vanish.
* `level` uses the preimage formula for the compact subgroup. The Lie
  lattice pulls back along the cell inclusion. For any pair of classes
  related after the action by a rational correction in the common
  covering Levi, `correction` lifts the relation to this cell by
  injectivity of the differential of its inclusion.

`change` combines the resulting facts into a class automorphism.
The correction acts by left translation in the Levi used to compute
the heights, so its common contribution disappears from the centered
vertices. Finally `ofStandard` uses reductivity of the cell Levi for
right invariance of Haar measure and the mass-one normalization on the
largest compact subgroups of the two stabilizers. It yields a transport
of the measured term for this pair of representatives.
