# Cancellation of Weyl discriminant factors on rational elements

For a rational general linear element $x$, `kpTraceFiniteWeyl` is the local `kpWeylDiscriminantFactor` of its base change to the completion used in the matching identity. `kpTraceInfiniteWeyl` is the square root of the archimedean absolute value of the Weyl discriminant raised to the place multiplicity. Thus a complex place uses the square of the usual absolute value before taking the square root.

`kpTraceFiniteWeyl_eq` transports the residue-normalized absolute value along the comparison of the two finite completions and uses base change of the discriminant. For regular semisimple $x$ the determinant of the ordinary Weyl differential gives nonvanishing of the discriminant. The finite places at which its norm differs from one form the finite set `kpTraceWeylSupport`.

`kpTrace_weyl_product` applies the number field product formula to the discriminant and takes square roots. The product over all archimedean places and any finite set containing the support is one. `kpTrace_matching_product` consequently removes the Weyl factors when multiplying local equalities for two regular semisimple rational elements, provided the finite set contains both supports. The local equalities are hypotheses, and the proof does not divide by orbital integrals.
