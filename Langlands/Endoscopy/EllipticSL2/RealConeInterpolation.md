# Which regular elliptic rows determine a central transfer value?

Fix a real nonsquare \(d\), group Haar measure \(\mu\), torus measure
\(dt\), scalar \(L\), and pinning parameter \(t\). Let \(z_0\) have
imaginary coordinate zero and real coordinate \(x\). Write \(C\) for
`Cone.factor μ dt L t` and \(D_x^\pm\) for the two `Cone.form` integrals.
The scalar can be the Tate normalization \(L=\mathrm{realLambda}(a)\).
The algebraic statement also allows arbitrary \(L\) and \(dt\), with
the same convention for division as `RealConeTransfer`.

For a subset \(S\) of the regular torus points, `Cone.rows` evaluates
each group test by `regularTransfer` with representative \(-1\) and each
torus test by its value at the same parameter in \(S\). The samples are
tagged to distinguish the two test spaces. `Cone.endpoint` takes the values

\[
 f\longmapsto pD_x^+(f)+mD_x^-(f),\qquad
 g\longmapsto c\,g(z_0).
\]

`Cone.interpolates_iff` says that on **each finite set of samples** one
common finite complex linear combination of the rows from \(S\) gives
these endpoint values exactly if and only if

\[
 p=cC,\qquad m=-cC,\qquad c=0\ \text{or}\ z_0\in\overline S .
\]

The combination may depend on the finite set. In `one_side_iff`, take
\(c=1\) and use just the rows with \(\epsilon\,\mathrm{Im}(z)>0\)
for either sign. `RealConeStable` supplies the closure condition.

## Proof

The group test \(f\) and its `testTransfer` have identical regular
rows. Thus `ArchCentral.Interpolates.eq` gives identical endpoint values.
Substitute `testTransfer_central` and use the two isolating tests from
`RealConeTests` to read off \(p\) and \(m\). If \(z_0\) is outside the
closure, the image of the closure in plane coordinates is compact and
misses the coordinates of \(z_0\). A smooth bump there gives a torus
test with value one at \(z_0\) and zero on \(S\). Comparing this with
the zero test forces \(c=0\).

Conversely, zero weight and the prescribed coefficients give the zero
combination. For \(z_0\in\overline S\), approach it within \(S\) using
the nontrivial filter induced on the subtype. The single row at the
varying point, multiplied by \(c\), tends to the required value for
every sample. This follows from continuity of the torus test or of
`testTransfer`, using its regular and central formulas. Apply
`ArchCentral.Interpolates.of_tendsto`, which uses closedness of the
linear image on a finite set of samples.
