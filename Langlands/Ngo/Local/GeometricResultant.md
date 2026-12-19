# The resultant equation in a common frame

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§1.10.3 and
3.11, one computes the local multiplicity of the resultant divisor in
split coordinates. `discResultant` is the power series obtained in a
chosen common frame by evaluating the product for a complementary half
of the roots. It uses the invariant ring over the ground field.

`extendParameter` pulls a parameter back along `discCoefficientExtensionMap`,
the map of discs induced by extending the coefficients of each power series.
`discCoefficientExtensionMap_over` tracks the ground field and
`generic_extension` uses the corresponding map of Laurent series fields
to preserve a condition on the punctured disc.

`discParam_transfer` shows that in the two induced frames the ambient
coordinate map is the restriction of the endoscopic one. The proof uses
`AffineChart.ambient_spec` and faithfulness of the spectrum functor.
It follows from `discParam_regular` and compatibility of discriminants
with field extension that the composite arc has nonzero discriminant
whenever the ambient parameter is generically regular semisimple.

`invariantScalarMap_resultant` compares the chosen equations under a
change of ground field. In the toral algebra this amounts to preserving
each linear form in the finite product. `extendArc_resultant` then
identifies the evaluation on the split arc over the larger field with
`discResultant`.
