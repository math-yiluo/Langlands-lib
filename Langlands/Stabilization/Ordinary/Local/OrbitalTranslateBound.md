# A finite majorant for translates of central-character tests

The restriction of germs to a smaller regular locus in Arthur,
*A stable trace formula III*, §3, pp. 30–31 and 35–38, motivates a
continuity question for orbital integrals under translation by the
center of a Levi. This auxiliary lemma works on the orbital quotients
of `Langlands.Endoscopy.Global.LocalOrbital`. It treats all small
left translations of the test argument while fixing the quotient.

Let \(H\) be `LocalTestData` at a number field place, with a system of
orbital measures. Suppose every test is continuous on each component
and at each point some test has nonzero value. For every test \(f\)
and component \(i\), `OrbitalTranslateBoundStatement` gives a finite
set \(S\) of tests and a neighborhood of \(1\) in that component
such that
\[
 |f_i(zx)|\ \le\ \sum_{g\in S}|g_i(x)|
\]
for every \(z\) in the neighborhood and every \(x\) in the component.

If the classical orbital integrals of all tests converge absolutely,
the statement also gives continuity at \(z=1\) of
\[
 z\longmapsto\int_{H_{i,a}\backslash H_i} f_i(zx^{-1}ax)\,d\dot x
\]
for each strongly regular \(a\). Here \(H_{i,a}\) denotes the full
point centralizer. This is the continuity condition `ShiftContinuous`
in `CentralOrbitalDetection`. No assertion that arbitrary left
translations preserve compact finiteness of the test is required.
The continuity and pointwise nonvanishing hypotheses on the space
of tests are explicit, including at archimedean places.
