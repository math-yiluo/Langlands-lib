# Orbital descent of a tensor test

`TwistedOrbitalDescentStatement` computes the raw integral `TraceFormula.twistedOrbitalIntegral` for the tensor push `P` used in `TwistedIsolationStatement`. Suppose that \(G,H\) are locally compact Hausdorff groups with Haar measures \(\mu,\nu\), that \(\mu\) is also right invariant and inversion invariant, and that \(\theta\) and \(\iota:H\to G\) are continuous. Assume `TwistedFibers ν θ ι V δ P`, including its support and fiber integration formulas. Given Schwartz–Bruhat tests \(u,b\) on \(G,H\), respectively, the result has two parts.

* For \(m\in V\), let \(C=Z_H(m)\) and \(Z=Z_{G,\theta}(\iota m)\). Supply an isomorphism of topological groups \(C\simeq Z\) induced by \(\iota\) and preserving the specified centralizer measures. The centralizer and left quotient measures on both sides satisfy `Tempered.IsCentralizerNormalized`. If the ordinary orbital integrand for \(b\) has compact support on \(C\backslash H\), then
  \[
  O^\theta_{\iota m}(P(u,b))=\delta^{-1}\left(\int_G u\,d\mu\right) O_m(b).
  \]
* For any \(y\in G\) whose twisted class misses \(\iota(V)\), the twisted orbital integral of \(P(u,b)\) at \(y\) vanishes for any quotient measure.

The first identity is the tensor and trivial twisting-character calculation behind Varma, *On descent and the generic packet conjecture*, Proposition 4.8(a–b), equation (4.3) and Remark 4.9, p. 128. The convention here uses the inverse of the first variable in the submersion there. The integrals use the Library convention \(x^{-1}\iota(m)\theta(x)\), without discriminant factors. The intended value of \(\delta\) is \(D(\theta)\). Converting this formula to normalized orbital integrals requires the discriminant comparison in addition. The support hypothesis on the quotient isolates the geometric properness needed for a compact lift. The statement does not construct the submersion, identify the centralizers or prove that properness.
