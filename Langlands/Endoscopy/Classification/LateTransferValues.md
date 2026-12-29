# Evaluating the local factors on transferred tests

`LateTransferValuesStatement` isolates the application of the two local character relations in the late component sum. The source calculations are Arthur, *The Endoscopic Classification of Representations*, §7.4, (7.4.7)–(7.4.16), and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §8.4, (8.4.1)–(8.4.10). The finite matching condition and the use of full component quotients give a sufficient criterion for this step.

Write $q$ for the local component quotient map and $a=q(s_\psi)$. On a test $f$ supported on the identity component, `componentTrace` at $y$ is

\[
 C_y(f)=[G:G^0]^{-1}\sum_{j\in\mathrm{Occ}}\langle y,\pi_j\rangle\,\Theta_{\pi_j}(f).
\]

The index is that of the actual subgroup of points. Each term retains its occurrence. At an **unshifted** component $y$, `TransferValue` admits two sources of a scalar. At zero it can come from the extended character of the specified general linear representation on a matching test for the principal embedding. Alternatively `TensorValue` uses an ordered endoscopic transfer for a representative $s$ of $y$, requiring $s$ in the plus subgroup for even orthogonal groups. The matching tests on the original group reproduce $f$ on every irreducible trace by a finite linear combination. The same coefficients apply to the products of the two packet distributions on the connected factors, each normalized by its own point index. Under `PointECR1` and `PointECR2` the resulting scalar equals $C_{y+a}(f)$ in both cases.

For a globalization `Γ`, `transferFactors` takes the distinguished function at a shifted global component to be the corresponding $C$ evaluated at its localization. At the origin this equals `arthurTrace` in positive standard degree. The more specific `PointMatched` condition is equivalent to existence of tensor decompositions at the local Arthur representative on every identity test. This equivalence retains the exact representative, even if another represents the same class.

`TransferProduct` factors each individual term $T(z)$ into a distinguished transfer value, a fixed positive real scale and a product of auxiliary transfer values, using the respective localizations of $z$. The conclusion `LocalValues` identifies this with the packet expression for every allowed tuple of auxiliary representatives. The result requires the two local relations also at these places. It leaves open the existence of matching decompositions, the global product expression, the normalization at the remaining places, and the evaluation of the discrete trace.
