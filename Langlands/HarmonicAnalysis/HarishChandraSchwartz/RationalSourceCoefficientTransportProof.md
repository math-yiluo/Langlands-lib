# The coefficient transport of Remarque VII.2.4

This module proves
`Langlands.HarishChandraSchwartz.RationalSourceCoefficientTransportStatement`
(module `RationalSourceAssociationTransport`). The theorem is
`Langlands.HarishChandraSchwartz.rationalSourceCoefficientTransport`.

The statement says that, at a special-vertex compact `K`, the Levi quotient
Haar measures normalized by `K` and compact pictures with compact `K`, every
Weyl section comparison datum `C` satisfies
`C.CoefficientTransportStatement`: for a full index `t`, an index `q`, a
compact Weyl lift `n : C.Lift t q`, a section `v` and an inducing
representative `A` of `t`, the coefficient of the compared section
`C.smoothComparison t q n v` at the orbit point of
`C.representative t q n A` equals the coefficient of `v` at the orbit point
of `A`. This is the identity `E_{P'}^G(°c_{P'|P}(s, ω) ψ) = E_P^G ψ` of
Lemme V.3.1 of J.-L. Waldspurger, *La formule de Plancherel pour les groupes
p-adiques (d'après Harish-Chandra)* (2003), printed p. 295.

The proof uses none of the hypotheses on `K`, on the measures or on the
compact pictures: `coefficientTransport_of_modularNormalization` proves
`C.CoefficientTransportStatement` for every comparison datum, given a
modular normalization of every semistandard index, and
`rationalSemistandardModularNormalization` (module
`RationalSemistandardModularNormalizationProof`) supplies that normalization
from the two hypotheses `hG : IsConnectedReductive G` and
`hi : IsMaximalSplitTorus i` of the statement alone.

## Route of the Lean proof

1. `componentCoefficient_componentOrbitPoint`. At a full index `x`, the
   component coefficient `C.componentCoefficient x v` at the orbit point
   `GlobalSynthesis.componentOrbitPoint a ha mu x A` of an inducing
   representative `A` is the Fourier fiber coefficient
   `rationalSemistandardFourierFiberCoefficient … x A (v.val A)` of the value
   of `v` at `A`. This is `SourcePacket.coefficientMap_representative`
   followed by a definitional identification.
2. `fiberCoefficient_fiberComparison`. In one fiber, the actual normalized
   comparison `C.fiberComparison t q n A` preserves the Fourier fiber
   coefficient. By `WeylSectionComparisonData.fiberComparison_isActual`, on
   the representative `A` the comparison is heterogeneously equal to the
   comparison at the unit parameter of a dynamic comparison family `U` whose
   defining property includes the preservation of the dynamic coefficient
   maps at the unit parameter. `fiberCoefficient_comparisonAtOne` (module
   `RationalSemistandardFourierFiberTransportProof`) turns that preservation
   into the preservation of the intrinsic fiber coefficients. This is the
   coefficient half of `rationalSemistandardFourierFiberTransport`; it needs
   neither the inversion invariance nor the normalization of the quotient
   measures.
3. `coefficientTransport_of_modularNormalization`. Rewrite both sides of the
   coefficient transport by step 1 and the compared section at `A` by
   `WeylSectionComparisonData.smoothComparison_apply` (the value of the
   smooth comparison at `A` is the fiber comparison of the value of `v` at
   `A`), and conclude by step 2.
4. `rationalSourceCoefficientTransport`. Introduce the data of the statement
   and apply step 3 with `rationalSemistandardModularNormalization hG hi`
   (module `RationalSemistandardModularNormalizationProof`).

The local instances `coefficientTransportParabolicLC` and
`coefficientTransportLeviLC` record that the parabolic subgroups and the
Levi subgroups of the dynamic presentations are locally compact, as closed
subgroups of `G(F)`.
