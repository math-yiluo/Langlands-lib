# External tensor characters on a product endoscopic group

`Langlands.Endoscopy.Generic.ExternalTraceStatement` gives the character
calculation behind the use of two factors in AGIKMS, *Local intertwining
relations and co-tempered \(A\)-packets of classical groups*, §§1.5–1.6
(pp. 19–23), Corollary D.1.3 (pp. 180–181) and §D.3 (pp. 183–188).
It is an auxiliary result derived from the definition of the distribution
character.

Let \(G,H\) be Hausdorff, locally compact, totally disconnected,
second countable topological groups with their Borel measurable structures
and Haar measures \(\mu,\nu\). Let \(f\) be a Schwartz–Bruhat function on
\(G\times H\) with a given finite pointwise expansion
\(f(x,y)=\sum_k u_k(x)b_k(y)\) into Schwartz–Bruhat functions of the factors.
For complex representations \(\rho,\sigma\) such that both factors and the
external tensor product are admissible, the statement asserts

\[
  \Theta_{\rho\boxtimes\sigma}^{\mu\times\nu}(f)
    = \sum_k \Theta_\rho^\mu(u_k)\,\Theta_\sigma^\nu(b_k).
\]

Here \(\Theta\) denotes `Character.distribution`, the finite-rank trace of
integrated action. The measure on the product is exactly `μ.prod ν`. The
expansion is fixed before choosing representations, so one expansion can
be used throughout a packet. The statement presupposes the expansion and
does not make any transfer or packet identification.
