# Pullback of degree-two classes and of the first Chern class

Let \(a\colon X\to Y\) be a morphism of schemes over \(\operatorname{Spec}R\),
both smooth and separated, with finite affine open covers \(U\) of \(X\) and
\(V\) of \(Y\), and a chart assignment \(\alpha\) such that \(a\) maps \(U_j\)
into \(V_{\alpha(j)}\).

`exteriorCechH2Pullback a ha α hα` is the map of explicit degree-two relative
de Rham modules `H2` induced by the pullback `exteriorCechTotalPullback` of
the exterior Čech–de Rham total complexes, transported through the
identifications `exteriorCechTotalH2Iso`. By `exteriorCechH2Pullback_mkQ` it
sends the class of an explicit cocycle to the class of the coordinates of the
pulled back total cochain. `exteriorCechH2Pullback_overlap` makes this explicit
for a cocycle \((0,\omega,0)\) whose only nonzero component is a Čech
one-cochain \(\omega\) of one-forms on the pair overlaps: its class goes to the
class of \((0,a^*\omega,0)\), where \(a^*\omega\) is `pullOneForms`. The total
cochain with these coordinates is the inclusion of \(\omega\) in bidegree
\((1,1)\), the total pullback acts there by pullback of exterior one-forms
(`exteriorCechBicomplexPullback_f`), and `pullExteriorCochain_one` identifies
this with `pullOneForms`.

For a line bundle \(L\) on \(Y\) with frames \(e_i\) on the charts \(V_i\),
`CoverTrivialization.pullback` gives the frames
\(a^*e_{\alpha(j)}\) of the pulled back line bundle \(a^*L\) on the charts
\(U_j\) (`LocalFrame.pullbackOn`). By `LocalFrame.transition_pullbackOn`, their
transition units are the pullbacks of the transition units
(`transitionUnit_pullback`). Logarithmic differentials commute with algebra
maps (`mapOne_dlog`), so the first Chern cocycle of the pulled back frames is
\((0,a^*\omega,0)\), where \((0,\omega,0)\) is the first Chern cocycle of the
original frames (`firstChernCocycle_pullback`). Hence
`firstChernClass_pullback`:
\[
a^*\,c_1(L)=c_1(a^*L)\qquad\text{in } H^2_{\mathrm{dR}}(X/R)
\]
computed on the covers \(V\) and \(U\).
