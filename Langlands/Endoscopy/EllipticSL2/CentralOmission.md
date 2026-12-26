# A missing elliptic transfer with prescribed central sign

For elliptic SL₂, `exists_realTransfer_central_omitted` and
`exists_padicTransfer_central_omitted` refine the independent prescription of
`OmittedClass` using the central image criterion of `CentralImage`. The
normalization of the transfer uses Kaletha, *Lectures on the Stable Trace
Formula with Emphasis on SL₂*, Example 3.37 (pp. 74–75). The refinement and
the construction of a test with prescribed value are derived here.

## Independent prescription

Suppose the family \((d_i)\) misses the nonsquare class \(e\). Fix Borel Haar
measures, additive character and pinning parameters, and a reference group
test \(f_0\) of central sign \(\varepsilon\), where \(\varepsilon^2=1\).
On the extra torus let \(g\) be a smooth compactly supported real-place test
or a p-adic Schwartz–Bruhat test satisfying

\[
 g(z^{-1})=g(z),\qquad g(-z)=\kappa_e(-1)\varepsilon g(z).
\]

There is a group test of that same sign with extra transfer \(g\), all
listed transfers equal to those of \(f_0\), and all regular stable integrals
equal to those of \(f_0\).

First use the unrestricted omission theorem to produce a test \(w\) giving
the desired family on the enlarged index set. This witnesses trace
compatibility. At the new index the central law holds by hypothesis. At the
old indices it follows from central translation applied to \(f_0\). The
central simultaneous image theorem now gives the desired group test.

## Value at the identity

Let \(S\) be a complex submodule of functions on a characteristic-zero
norm-one torus containing the continuous complex characters, and suppose
those characters separate points. `exists_central_torus_test` gives, for
every \(c\in\mathbb C\), a function in \(S\) satisfying both laws and taking
value \(c\) at the identity. Choose the trivial character for central value
\(+1\). For \(-1\), separate the distinct elements \(-1\) and \(1\) by a
character. Its value at \(-1\) squares to one and differs from one, so is
\(-1\). In each case `symmetrizedCharacter` gives the function
\(c(\theta(z)+\theta(z^{-1}))/2\), which has the required value and symmetries.
