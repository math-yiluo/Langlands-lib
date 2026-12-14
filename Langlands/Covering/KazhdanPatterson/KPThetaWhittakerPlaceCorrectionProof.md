# The Whittaker correction at an added place

`kpThetaWhittakerPlaceCorrection` proves `KPThetaWhittakerPlaceCorrectionStatement`,
the identity of Kazhdan and Patterson, *Corrections to Metaplectic forms* (1985), p. 419.
For a sufficiently large finite set \(S\), a place \(v\notin S\), a coefficient function
\(c'\) at \(S\cup\{v\}\) and \(\eta\in\widetilde H_{\mathbb A}(S)\), put
\(c_v(u)=c'(\eta\,\iota_v(u))\). The identity is
\[
  \sum_{u\in H_v\backslash\widetilde H_v} c_v(u)J_v(u)=T_v\,c'(\eta).
\]

First, `kpThetaWhittakerPlaceRelationsStatement_of_sections` applies
`kpThetaPlaceKernelSections` to sections whose local factor at \(v\) lies in the
kernel of the long intertwining integral. By `kpPlaceSetWhittakerSeparation`, the
vanishing obtained this way gives the kernel relation for each fixed \(\eta\).
Thus the combination of local Jacquet integrals with coefficients \(c_v\) vanishes
on that kernel.

Next, `kpThetaWhittakerPlaceCorrectionStatement_of_relations` uses the transformation
law of \(c'\) to obtain the local equivariance of \(c_v\) outside a finite set of
places. Together with the kernel relation, this allows
`kpLocalExceptionalSphericalWhittaker` to evaluate the combination on the normalized
spherical vector. Its value is \(T_v c_v(1)\), and \(\iota_v(1)=1\) gives the formula.
