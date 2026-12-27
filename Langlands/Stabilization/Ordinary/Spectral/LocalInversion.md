# Local inversion from the ordinary inducing characters

Arthur, *A stable trace formula I*, §6, p. 85, (6.4)–(6.5),
distinguishes the rows coming from global elliptic data from the
local data over \(F_V\) used for inversion. The spectral definitions
on pp. 88–89 use the same distinction. This module proves a
sufficient criterion for inversion on a unitary part of the spectrum.
It uses the ordinary level traces of §3, pp. 38–39.

## Interpolation on a Levi

Let \(D\) be ordinary character data and \(M\) an inducing Levi.
Write \(t_\rho(f)\) for `D.ordinary M ρ f` on the level tests for
\(M\). Assume a family of `LevelKernel` for the given measures
whose span separates points, is closed under pointwise products and
complex conjugation and contains an element nonzero at the identity.

For any class \(\pi\), `KernelAlgebra.detects` finds a kernel acting
nontrivially. Its compression at \(\pi\) has positive dimension and
full matrix image, so some compressed test has nonzero trace.
`LevelKernel.interpolate` realizes that matrix at \(\pi\) and zero
at every other member of a prescribed finite set. `MatrixCompression.ordinary`
identifies the traces with the \(t_\rho\). By induction, `interpolateLevi`
realizes arbitrary values on any finite set. The induction step adds
a multiple of the isolating test to correct one coordinate.

## Recovery from transferred tests

`LocalInversion D M π` selects finitely many indices \(j\), with
orbital matching from a common source, a stable functional on each
target quotient and a finitely supported row \(\Delta_j\). It
requires the following two properties of ordinary tests.

* For each \(j,f\) there is a matching target test on which the
  stable functional takes value \(\sum_\rho\Delta_j(\rho)t_\rho(f)\).
* If for every \(j\) there is a matching target test with stable
  value zero, then \(t_\pi(f)=0\).

`evaluate` sends \(f\) to these sums. The properties imply that its
kernel lies in the kernel of \(t_\pi\). A linear section onto the
range gives a functional there, which extends to a linear functional
`inverse` on all tuples. `inverse_evaluate` recovers \(t_\pi\).

Given any function \(a\) on the unitary classes, interpolate it on
the union of the row supports together with \(\pi\). This proves
`recover`,
\[
 \mathrm{inverse}\left(
    \left(\sum_\rho\Delta_j(\rho)a(\rho)\right)_j
 \right)=a(\pi).
\]
`factors` takes \(a\) to be a single coordinate vector. These
identities determine the inverse on the image, independently of the
extension outside it. The existence of local data with the two
properties and of the family of level kernels remains an input.
The argument gives no detection assertion for global data alone.
