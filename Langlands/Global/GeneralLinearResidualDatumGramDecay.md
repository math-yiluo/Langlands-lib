# Gram decay and exponential evaluations

`HasDecayingGramRay` is a Hilbert-space condition motivated by restricting a translated packet to a line \(v(t)\). The norms must be bounded for \(t\ge 0\) and \(\langle v(r),v(t)\rangle\) must tend to zero as \(t\to+\infty\) for each fixed real \(r\). A uniform diagonal bound and bounds on the reversed entries by \(D_r\exp(-tA)\) with \(A>0\) suffice, by conjugate symmetry and the inner product formula for the squared norm.

`HasDecayingGramRay.weak` proves weak convergence to zero in a complete space. Project the test vector onto the closed span of all translates. Finite linear combinations have the asserted limit by linearity and conjugate linearity. Approximation in norm then gives the result by Cauchy–Schwarz and the positive-ray bound.

If \(\langle x,v(t)\rangle=\exp(-at)\) for every real \(t\), `positive` gives \(\operatorname{Re} a>0\) by choosing a positive time where the norm is below one. Under the extra identity \(\langle v(-r),v(-t)\rangle=\langle v(t),v(r)\rangle\), the reversed ray satisfies the same decay hypotheses. Applying `positive` also to \(-a\) gives the contradiction in `not_exponential`. This criterion uses only the Gram entries and does not require a group action on the ambient space.
