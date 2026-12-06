# Functorial specialization on the arithmetic trait

Let \(b\colon T_0\to\operatorname{Spec}k\) be the structural map of the arithmetic
origin trait and \(j_0\colon\eta_0\to T_0\) its generic immersion. The arithmetic
specialization triangle of Fu (2014), Lemma 4.1, pp. 112–113, uses the arrow
from the pullback of the closed fibre to the input complex. The underlying
geometric specialization cone is the construction of SGA 7 XIII (1.4.2).

`traitSpecializationCounitCone` constructs a functorial distinguished triangle
on the counit \(Lb^*Rb_*K\to K\). When the restriction \(Rb_*K\to Li_0^*K\)
is invertible, its image under \(Lb^*\) gives the isomorphism of first vertices
with the specialization triangle. The adjunction formula for
`traitSpecializationMap` gives commutativity on the first arrow.
`traitSpecializationGenericConeIso` restricts the resulting isomorphism of
third vertices to \(\eta_0\).

For the same invertible restriction, localization identifies the third vertex
of the functorial triangle with the derived extension by zero of its generic
restriction. `isIso_traitSpecializationCounitConeExtension` transports the
localization isomorphism of the chosen specialization cone using naturality of
the extension-by-zero counit.
