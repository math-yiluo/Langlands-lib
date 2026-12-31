# Rational dependence of the relative limit on the spectral parameter

`faceLaurent` proves `FaceLaurentStatement` using the scalar argument of
`LaurentLimit` and its matrix version `LaurentMatrices`.

Fix a chamber and write $J_t,O_t$ for the standard and opposite operators at
displacement $t$, and $P_t=O_tJ_t$. The two `StandardPair` fractions give
separated fractions for these operators at each of $t=0,\ell,\ell/2$.
Indeed `shift` is continuous by pointwise continuity of evaluation before
passing to the quotient. On the regular set, $J_0$ is invertible and
$P_0$ is a unit. Hence $J_0^{-1}=P_0^{-1}O_0$, by testing on the image of
$J_0$. This permits inversion solely in the endomorphism algebra of the base
block. Smoothness at zero in `RegularData` supplies continuity of
$P_{\ell/2}$ there. The matrix calculation now applies to
\[
  P_0 P_{\ell/2}^{-1} J_0^{-1} J_\ell .
\]

Compose with the polynomial test and take the trace. At a face $Q$ each
index $Q\cup P$ belongs to the original chamber system. Multiply its trace
by the inverse theta factor for $P$ in the Levi system. This factor depends
only on $\ell$, so it is an allowed coefficient function even when singular.
Adding these terms gives the separated fraction `trace_sum`.

For each regular spectral parameter, `regularWeight` gives the smooth
operator germ. `FaceTransport.restrict_germ` restricts it to the face and
`banachWeight` gives the relative scalar limit by the continuous trace
pairing with the test. Density of the common theta domain identifies the
limit with `faceWeight`. Finally `Fraction.limit` yields the single Laurent
fraction and continuity throughout the given regular set.
