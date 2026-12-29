# Transport of normalized local orbital integrals

The stable products in Arthur, *A stable trace formula III. Proof of the main theorems*, §3, pp. 39–41, (3.10)–(3.12′), use a common central character. The following calculation explains the ordinary summands of the finite rows in `LeviProjectionTable`. It applies to the local quotient measures and central offsets used there.

`OrbitalLift.WithImage m μ σ` requires an invariant stabilizer Haar measure whose image under the inclusion is $\sigma$, with $m$ satisfying the Weil integration formula for that Haar measure and the ambient measure $\mu$. This is the normalization in `HaarFamily.LocalAt` with the two ambient measures made explicit.

For equal closed subgroups the image determines the subgroup measure by measurable embedding. Uniqueness in the Weil formula then determines the quotient measure. `WithImage.central` applies this observation to a central multiple $kx$ of $x$. If $f(ky)=b f(y)$ for all $y$, the orbital integral at $kx$ is $b$ times the one at $x$, by comparison on quotient representatives. `WithImage.move` transports the normalization by the centralizer and quotient homeomorphisms for conjugation. Combining these results with invariance of the integral under this transport gives `WithImage.conjugate` for $k g x g^{-1}$ with the conjugated stabilizer image. It assumes ambient Haar measure.

For a local point $p$ set $s(p)$ equal to `StableShift.offset`, the translation from the chosen reference stable class. `HaarFamily.summand` is
\[
  \zeta_v(s(p))\, O_p(f).
\]
For $q=z g p g^{-1}$ with free central action on the geometric class of $q$, one has $s(q)=z s(p)$. The factor $\zeta_v(z)$ cancels the factor $\zeta_v(z)^{-1}$ in the integral. Hence `summand_eq` identifies the summands for any two such representatives with locally compatible measures for the same `HaarFamily`. Every embedded local test has the requisite equivariance by `LeviPlaceTests.heckeFactor`.

Finally `summand_weight` identifies the product of the inverse row weight and a measured coordinate with this summand evaluated using `HaarFamily.reference`. The measure ratio cancels by `OrbitalLift.integral_scale`. This last identity holds for the reference selection itself. Applying the invariance result to that selection requires local Weil compatibility at the points involved.
