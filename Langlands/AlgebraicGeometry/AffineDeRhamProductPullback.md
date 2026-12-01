# Naturality of the de Rham product comparison for product morphisms

Let \(X\), \(Y\) and \(X'\), \(Y'\) be separated schemes over
\(\operatorname{Spec}R\) with finite affine open covers \(U\), \(V\), \(U'\),
\(V'\), and let \(P=X\times_RY\) and \(P'=X'\times_RY'\), given as pullback
squares with projections \(p_1,p_2\) and \(p_1',p_2'\). Suppose given morphisms
\(f\colon X'\to X\) and \(g\colon Y'\to Y\) over the base with chart
assignments \(\alpha\), \(\beta\) such that \(f\) maps \(U'_i\) into
\(U_{\alpha(i)}\) and \(g\) maps \(V'_j\) into \(V_{\beta(j)}\), and a morphism
\(k\colon P'\to P\) over the base with \(p_1k=fp_1'\) and \(p_2k=gp_2'\).

`productAffineCover_le_preimage` shows that \(k\) maps the product chart
\(p_1'^{-1}U'_i\cap p_2'^{-1}V'_j\) into the product chart indexed by
\((\alpha(i),\beta(j))\). Hence the pullback `exteriorCechTotalPullback` along
\(k\) with the chart assignment \(\alpha\times\beta\) is defined on the
exterior Čech–de Rham total complexes of the two affine product covers.

`productTensorToAffineCover_pullback` states that the degreewise comparison
`productTensorToAffineCover`, from the tensor of the two exterior Čech–de Rham
total complexes to the total complex of the affine product cover, commutes with
the pullbacks: applying `tensorOfTotalsMap` of the two factor pullbacks and then
the comparison for \(P'\) equals applying the comparison for \(P\) and then the
pullback along \(k\).

## Proof

`tensorOfTotalsMap_tensorTotalInclusion` computes the map of tensor complexes
induced by two maps of bicomplexes on an included pure tensor: it applies the
two maps to the two factors. On such a tensor, the comparison is the signed
front and back exterior product cochain `affineProductExteriorCochain`
(`productTensorToAffineCover_ι_tmul`). Its value on a tuple of product charts
is the product, in the exterior algebra, of the pullbacks along \(p_1\) and
\(p_2\) of the two input forms on the front and back faces
(`coe_affineProductExteriorCochain`).

`pullExteriorCochain_affineProductExteriorCochain` shows that pulling this
cochain back along \(k\) gives the product cochain of the two pulled back
input cochains. Pullback of forms is multiplicative
(`coe_mapExterior_of_coe_eq_mul`), and the composite algebra maps on sections
induced by \(k\) followed by \(p_1\) and by \(p_1'\) followed by \(f\) agree
because the two composite morphisms are equal
(`sectionAlgHomOver_comp_eq_comp`); the same holds for the second factor.

The two linear maps then agree on all included pure tensors, which span each
term of the tensor complex (`tensorOfTotals_hom_ext`). The final extension
step is a lemma whose four linear maps are variables, so that the comparison
maps are never unfolded.
