# Uniform cones in the regular set of an elliptic Cartan

`RealReductiveGroup.exists_regular_cones` concerns an elliptic Cartan
subalgebra of a group with connected real points, with positive roots
\(P\). Let \(V=\mathfrak h\cap{}^0\mathfrak g\). For every neighborhood
\(U\) of zero in \(V\) there are a constant \(0<c\le 1\) and a finite
family of compact subsets of \(V\), each with nonempty interior. For any
regular \(x\) on the ρ-cover one member \(K\) of this family satisfies
\[
 tZ\in U,\qquad
 |\xi_\alpha(x\widetilde{\exp}(tZ))-1|\ge ct
 \qquad(0<t\le 1,\ Z\in K,\ \alpha\in P).
\]
Here the root characters are evaluated on the projection to the Cartan
subgroup in the zero group. Thus both sheets use the same estimate.

This is a geometric variant of the final ray argument of Wallach,
*Real Reductive Groups I* (1988), §7.A.4.2, printed pp. 278–280,
used for the compact Cartan estimate in §7.4.6, printed p. 247. The
finite family and nonempty interiors allow averaging over the directions.

## Proof

Work near a fixed Cartan element \(a\) and write a nearby point as
\(a\exp X\). Write \(L_i\) for a positive root restricted to \(V\)
and \(\chi_i=\xi_i(a)\). In this chart the character is
\(\chi_i\exp L_i(X)\). Each \(L_i\) has zero real part. By continuity,
choose \(r>0\) with \(B(0,r)\subset U\) so that on \(B(0,2r)\) each
\(|L_i|\le 1/2\) and each character with \(\chi_i\ne1\) stays a
positive distance from one.

For regular points with \(\|X\|<r\), record the set of indices with
\(\operatorname{Im}L_i(X)>0\). For each realized pattern choose a
representative \(Y\). At indices with \(\chi_i=1\), regularity implies
\(\operatorname{Im}L_i(Y)\ne0\). A small closed ball around \(Y\) in
\(B(0,r)\) preserves these signs and bounds these absolute imaginary
parts below by \(2c\) for all sufficiently small positive \(c\).
For every \(Z\) in this ball, the matching signs give
\(|\operatorname{Im}L_i(X+tZ)|\ge 2ct\) at these indices. The estimate
\(|e^z-1-z|\le |z|^2\) for \(|z|\le 1\) implies
\(|e^z-1|\ge |\operatorname{Im}z|/2\) for \(|z|\le 1/2\).
This proves the claim at the indices with \(\chi_i=1\). At the other
indices the bound on \(B(0,2r)\) suffices since \(t\le 1\).

The exponential is open, so the charts cover the compact Cartan subgroup.
Take a finite subcover. In Lean the choices hold eventually as \(c\) tends
to zero from above and the finite family increases under inclusion.
Intersecting these conditions over the finitely many sign patterns and
chart centers gives a single constant and family.
