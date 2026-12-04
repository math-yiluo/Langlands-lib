# The vector part of the Moy–Prasad value in a unitary chart

Let `Q` be a valued unitary chart with `Q.IsMoyPrasadChart`, and let `θV` be a map
of rational points into the generic Lie algebra with `IsBlockVectorLie`, that is, an
additive map on the root group with values in the weight-`a` space that vanishes on
the doubled root group and has the infinitesimal torus-commutator property.

- `HeisenbergNormalForm.ratVec_chartPoint`: the vector chart coordinates of the
  rational chart point `incl(w) · sec(x)` are `x`.
- `map_lieOf_ratVec_eq`: for a rational point `g` of `Q.U`, the image under `j_U` of the
  chart tangent whose vector part is the vector chart coordinate of `g` and whose
  central part is zero equals `θV (j_U g)`. The chart tangent is identified with the
  quotient root-point Lie vector (`map_lieOf_ratVec_zero_eq_quotientRootPointLie`),
  which satisfies the torus-commutator characterization modulo the doubled root.
  Since `θV (j_U g)` satisfies the same characterization,
  `IsTorusCommutatorTangent.eq_of_double` identifies the two vectors.
- `ratVec_parameterPoint`: by the chart identity, the vector chart coordinates of the
  chart image of `p = (u, v)` are `A u`.
- `map_lieOf_vector_eq`: combining these, the image of the chart tangent `(A u, 0)`
  is `θV` of the coordinate point of `p`.
