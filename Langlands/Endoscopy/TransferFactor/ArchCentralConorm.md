# Fixed tests at rational conorms

`ArchCentral.Coordinates` relates the local translation law in
`ArchCentralFamily` to the global averaging argument in
`Stabilization.TwistedElliptic.OrbitalAverage`. This is a deduction from those
two constructions. The hypotheses separate unaveraged transfer from the
effect of translating a single choice of tests.

Let \(P_i\) be a finite family of local charts with matching tests \(f_i,g_i\),
central translations \(z_i(x),w_i(x)\) and transfer multipliers \(a_i(x)\).
Here \(x\) belongs to the positive twisted split centre. The map \(n\) on
split centres is the one in the endoscopic measure data. Evaluation on the
source at \(xy\) must give the coordinates \(z_i(x)y_i\). On the endoscopic
central form evaluation after the chart action of \(n(x)\) must give
\(w_i(x)y'_i\). Each product of local values is multiplied by a fixed function
invariant under these translations. Write \(f_0,g_0\) for the resulting
adelic functions.

`PureMatching` assumes equality of the two unaveraged orbital integrals at
every linked rational conorm, for every tuple of locally matching tests with
these same evaluation maps and fixed factors. This includes singular conorms.
It is a substantive hypothesis. Strong regular matching alone supplies no
such global comparison here.

The local theorem `Transfer.Archimedean.centralTranslation` gives matching
after pulling back \(f_i\) by \(z_i(x)\) and multiplying the pullback of
\(g_i\) by \(w_i(x)\) by the scalar \(a_i(x)^{-1}\). The coordinate laws
identify the two assembled functions with
\[
 T_x f_0,\qquad a(x)^{-1} S_{n(x)}g_0,\qquad a(x)=\prod_i a_i(x).
\]
Applying `PureMatching` proves `normalized`. Pulling the scalar through
the stable orbital integral by `orbital_smul` gives `weighted`
\[
 O_r(S_{n(x)}g_0)=a(x)\, O_{U.\mathrm{pair}}(T_x f_0)
\]
for every linked triple, point and orbital datum \(r\). No tests are
reselected as \(x\) varies.

If the multiplier is trivial, `matchesTranslates` gives the simultaneous
comparison. `averagedMatching` then applies `OrbitalAverage.averaged` with
its measure and regularity hypotheses, including the test conditions on
\(f_0,g_0\). Neither the choice of coordinates nor cancellation for any
particular global normalization is asserted here.
