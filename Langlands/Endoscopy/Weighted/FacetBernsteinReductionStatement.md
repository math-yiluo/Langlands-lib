# Alcove hypotheses for the Bernstein realization

`BernsteinRealizationReductionStatement` isolates three inputs for the
construction of the principal series in `FacetHeckeRealization`.

* `IwahoriBruhatStatement` in `FacetHeckeFormula` gives the unique
  Iwahori–Weyl label of each double coset of the pointwise alcove fixer.
* `IwahoriHeckeCornerStatement` in `FacetHeckeRealization` identifies the
  complex presentation with the convolution corner for this compact open
  fixer, sending standard elements to the double coset operators of their lifts.
* `AlcoveStepStatement` in `FacetHeckeDescentStatement` gives a reflection
  decreasing the number of separating walls by one whenever this number
  is positive for a regular position.

The conclusion is `BernsteinRealizationStatement` in full, including the
minimal parabolic, the kernel and image over the height group algebra,
the coefficientwise action, the spherical sum, the unit, evaluation at the
identity and uniqueness of the spherical coordinates.

The reason for this reduction is that the first two inputs describe
products of double cosets. Descent then allows induction on length, both
to control the labels in a product and to obtain spanning in the quotient.
All three inputs and the conclusion concern a single field.
