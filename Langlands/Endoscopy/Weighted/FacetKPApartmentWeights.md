# Cocharacter projections on chart and apartment lattices

Fix a rational cocharacter of a group \(G\) over the local field \(F\).
The operators `Lie.FiniteCoordinates.weightPart` in `FacetProjectionProof`
project the Lie algebra onto the weight spaces. This module compares these
operators with the two lattice descriptions used in `Chart.KPLatticeAt`.

The first comparison identifies each operator with the corresponding
Laurent coefficient of the universal adjoint action of the cocharacter.
The two formulas agree on each weight space by the power character formulas
in `FacetProjectionProof` and `Dynamic.RingLieProof`. The same argument and
functoriality of weights under the differential of an inner automorphism give
`weightPart_adjoint_innerIso`. Both arguments use the spanning theorem
`Lie.iSup_weightSpace_powerHom_eq_top` over \(F\).

* For a cocharacter in the split torus of the building datum,
  `kpLieFiltration_weightPart` gives stability of every lattice of that
  apartment under each projection. At nonnegative depth use the Lie module
  of the integral Moy–Prasad model. The cocharacter lifts to the depth-zero
  model, which acts on the model at the given depth.
  `IntegralModel.weightCoeffs_lieMap` identifies each coefficient with the
  generic image of an integral coefficient. For arbitrary depth the
  defining membership condition tests scalar multiples at nonnegative
  depth. The projections commute with these multiples.
* For a cocharacter satisfying `Chart.InApartment`,
  `Chart.InApartment.splitBound_weightPart` gives stability of the rational
  split bounds. `Chart.splitWeightPart` defines the projection in toral
  and root coordinates. In the expansion over the separable closure, projection
  onto weight \(n\) keeps the toral part just when \(n=0\), and keeps
  exactly the root coordinates of weight \(n\). This follows on each
  rational weight space from `InApartment.weight_support` and extends by
  addition. Replacing any of the other coordinates by zero preserves its
  required valuation inequality.
