# Evaluation on a proper point section

Let \(p:Y\to s\) be proper over the geometric base point and let
\(b:s\to Y\) be a proper section. The morphism given by the unit for
\(b^*\dashv Rb_!\) followed by the composition and identity comparisons
maps \(Rp_!K\) to \(b^*K\). `PointSheetCounitStatement` identifies this
map with the composite
\[
Rp_!K\longrightarrow Rp_*K\longrightarrow b^*p^*Rp_*K
  \xrightarrow{b^*\epsilon_p} b^*K.
\]
The middle arrow uses the identity comparison and the section equation.
The last arrow uses the ordinary counit. The formula requires only
properness of the two maps and the section equation.

`properUnit_comp_id` proves this formula. First, for any factorization
\(p\circ b=g\), the proper comparison for composition moves the two
compactly supported direct images to ordinary direct images. Naturality
cancels the proper comparison at the section. The conjugate composition
identity `map_unit_comp_conjugateIsoEquiv_inv_app` from
`WeilConjectures.TraceFormula.LefschetzVerdier` rewrites the remaining
unit as the unit at \(g\) followed by the image of the counit at \(p\).
When \(g\) is the identity, `unit_map_comp_conjugateIsoEquiv_hom_app`
removes that unit through the identity isomorphism.

`pointSheetEvaluation_eq_counit` specializes the calculation to `toPoint`
and identifies its left side with `pointSheetEvaluation`.
