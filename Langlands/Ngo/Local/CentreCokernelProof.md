# Geometric components and the auxiliary image

`centreCokernel` proves `CentreCokernelStatement`, the cokernel calculation
of Ngô, Proposition 3.9.7, p. 53, with the target expressed as the
auxiliary image of Corollary 3.9.6, p. 52. We use the tame coordinates
of `TameTorusQuotient`. Write
\(A=Y_I\) and \(B=X_I\) for the cocharacter and character coinvariants.

Apply `diagonalComponents` to \(X/Q\) and \(B\). The latter is finitely
generated because the projection from \(X\) is surjective. By naturality
for the restriction \(B\to X/Q\), the map of spectra induces precisely
`centreToFixed` on the two component groups.

The cyclic pairing from `cyclicCentreImage` gives an isomorphism from
\(A_{\mathrm{tors}}\) to the characters of \(B_{\mathrm{tors}}\) with
values in \(K^\times\). Use its inverse for \(j\). The lemma `tameFixed_class`
lifts the class assigned by \(j\) to a cocharacter and checks the two
conditions defining its tame quotient value. The order of a constant is
zero, as is the pairing of the cyclic sum with a torsion class. On a
character with zero cyclic sum the leading coefficient is the constant
itself, and the required value is the formula for the cyclic pairing.
Precomposition with restriction gives the same conclusion for central
points. Since a tame quotient exists and every geometric component has
a point, the equality on constant fixed points determines \(j\).

Finally `cokernel_equiv` takes the map from \(A\) onto the image of the
auxiliary coinvariant map. By `tameCentre_image`, its kernel consists
exactly of the classes of constant central points. Surjectivity onto
components identifies this subgroup with the range of
`centreToCoinvariants`. The first isomorphism theorem gives the required
cokernel isomorphism. Lifting first to \(A\) and then to \(Y\) shows
that its specified values on cocharacters determine it uniquely.
