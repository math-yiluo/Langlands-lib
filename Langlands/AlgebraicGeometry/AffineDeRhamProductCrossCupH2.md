# The geometric cross cup in the degree-two product comparison

Let `X` and `Y` be smooth separated schemes over `Spec R` with finite
affine open covers `U` and `V`, and let `P` be their fibre product with the
affine product cover `W`, the structure map `πP` being smooth and separated.
The theorem `productTensorH2Iso_tensorDegreeOneCycles` computes the
isomorphism `productTensorH2Iso` from the degree-two cohomology of the tensor
of the two exterior Čech–de Rham total complexes to the explicit H² of `W`
on one class: the included tensor of two actual one-cocycles `x` and `y`
goes to the cup `cupH1ToH2` of the pullbacks of their classes along the two
projections `p₁` and `p₂`.

The isomorphism, and hence the theorem, take the low-degree
Alexander–Whitney comparison
`Bicosimplicial.AlexanderWhitneyLowDegreeQuasiIsoStatement` as an argument;
the theorem `Bicosimplicial.alexanderWhitneyLowDegreeQuasiIso` supplies it.

The lemma `cochainOne_ofMorphism` states that, for the local-lift pullback
built from a global morphism of schemes, the correction term vanishes and
both coordinates of a one-cochain are the ordinary pullbacks of functions
and one-forms. So the pullbacks in cohomology are the ordinary ones.

## Proof

The value on a class is computed from cochains by a generic lemma in which
the morphism of complexes is a variable: for a composite `E`, then the map
induced by a cochain map `φ` on H², then the explicit cocycle quotient, the
value on the class of a cycle is the class of the explicit coordinates of
`φ` applied to the cochain of a cycle representing the image under `E`. It
is applied with `φ` the product comparison `biCechExteriorToAffineProduct`
and `E` the tensor regrouping `productTensorTotalH2Iso`. The image cycle is
given by `productTensorTotalCyclesTwoIso`, its cochain by
`productTensorCochainEquiv`, the comparison on it by
`productTensorToAffineCover_apply`, and its explicit coordinates by
`productTensorToOrdinary`. On the tensor of the cochains of `x` and `y`,
`productTensorToOrdinary_tensorDegreeOneCochain` gives the cochain cup of the
two pulled back cochains, and `cupH1ToH2_class` identifies its class with
the cup of the two classes.

## The cross cup map

`crossCupH1` is the linear map
\(H^1_{\mathrm{dR}}(X/R)_U\otimes_R H^1_{\mathrm{dR}}(Y/R)_V\to
H^2_{\mathrm{dR}}(P/R)_W\) induced by the bilinear map
\((x,y)\mapsto p_1^*x\cup p_2^*y\). Here the pullbacks are
`schemePullbackH1` along the two projections with the chart assignments
`Prod.fst` and `Prod.snd`, and the cup product is `cupH1ToH2`.
`crossCupH1_tmul` evaluates it on pure tensors.
`productTensorH2Iso_tensorDegreeOneCycles_crossCup` restates the main
theorem: the product isomorphism sends the class of the included tensor of
two one-cocycles to `crossCupH1` of the tensor of their classes.
