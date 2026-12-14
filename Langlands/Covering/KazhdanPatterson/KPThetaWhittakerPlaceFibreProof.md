# The Whittaker fibre identity at an added place

`kpThetaWhittakerPlaceFibreStatement` proves `KPThetaWhittakerPlaceFibreStatement`
by applying `kpThetaWhittakerPlaceFibreStatement_of_splitting` to the splitting
and correction theorems. This gives the coefficient relation of Kazhdan–Patterson,
*Corrections to Metaplectic forms*, p. 419, multiplied by the Jacquet integral
\(\Lambda_S(\eta,f)\).

The reduction takes the union of the two finite exceptional sets and the
non-tame places. For \(S\) containing this union and \(v\notin S\), it chooses
Haar measure giving the local ring of integers volume one. With this same
measure in both theorems, write \(J_v(u)\) for the local spherical Jacquet
integral. By `kpThetaWhittakerPlaceSplittingStatement`,
\[
\Lambda_{S\cup\{v\}}(\eta\,\iota_v(u),f)
  = \Lambda_S(\eta,f)\,J_v(u).
\]
The factor \(\Lambda_S(\eta,f)\) is independent of the local coset, so it
comes out of the sum. The remaining sum is evaluated by
`kpThetaWhittakerPlaceCorrection`,
\[
\sum_{u\in H_v\backslash\widetilde H_v} c'(\eta\,\iota_v(u))\,J_v(u)
  = T_v\,c'(\eta),
\qquad T_v = \texttt{kpWhittakerCorrection}\ r\ \{v\}.
\]
Multiplication by the common factor gives the asserted identity even when
\(\Lambda_S(\eta,f)=0\).
