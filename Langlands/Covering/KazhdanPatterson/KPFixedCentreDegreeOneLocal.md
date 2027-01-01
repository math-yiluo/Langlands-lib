# Finite targets in covering degree one

`kpDegreeOnePullback` gives the action on the original representation
space through the projection of a degree-one cover. The module uses the
projection argument of `KPDegreeOneLiftExistence` for the local target
problem of `KPFixedCentreOccurrence`. For this purpose only admissibility,
irreducibility and the specified scalar action are needed. This allows
induced representations among the local components.

* `IsKPMeticRepresentation.isAdmissible` works in any covering degree.
  Each essentially square-integrable block is admissible. Apply
  `BaseChange.isAdmissible_normalizedProductInduced` to the blocks and
  transfer admissibility by the equivalence in the metic witness.
* `kpDegreeOnePullback_lift` proves the fixed-centre character identity
  for an irreducible admissible ordinary representation over a
  characteristic-zero nonarchimedean local field. Use `orderOneCoverEquiv`
  to transport admissibility, irreducibility and regular character values.
  The coefficient group is trivial. Projection is injective and maps a
  central element to a scalar, so compatibility on scalar lifts gives the
  required action of the whole centre. Each first-power fibre is a
  singleton, the star lift ratio is trivial, and `kpCharacterLiftConstant_one`
  gives the required normalization.
* `KPTraceCoverData.degreeOneTarget` takes an irreducible admissible
  ordinary component, the source central character, a compatible global
  covered character and the indicated completion identifications. The
  local scalar relation follows from `IsKPCompatibleCentralCharacter.finite_power`
  and `IsCuspidalRealizationLocalComponent.scalar_eq_place`. This gives a
  target for every choice of local splitting.
* `KPTraceCoverData.finiteCharacterLifts_degreeOne` chooses the models from
  the irreducible metic witnesses at every finite place. It requires no
  separate local correspondence hypothesis in this degree.

These are local models. The module does not realize their product in the
global discrete spectrum.
