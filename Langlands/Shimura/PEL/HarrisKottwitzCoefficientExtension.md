# Extending morphisms of locally constant coefficients from the generic fibre

On a locally Noetherian scheme with integrally closed domain stalks, restriction
to a dense open gives a bijection on morphisms into a finite locally constant
module sheaf. The coefficient universe lift preserves local constancy and is
fully faithful. In the larger universe the result follows from
`isIso_unit_upperStarLowerStarAdjunction_of_isDomain_stalk`, since an étale
scheme over the model again has domain stalks. The inverse-image comparison
transports the bijection back to the original coefficient universe.

`finiteLocallyConstantDiagramExtension` lifts the morphisms of a diagram when
extensions of its objects and generic comparison isomorphisms are supplied.
The functor laws follow by uniqueness of the lifts, and the comparisons form
a natural isomorphism. The generic inclusion of a smooth scheme over a
trait satisfies the dense-open hypotheses by smoothness and normality.
