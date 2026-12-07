# Integration of the simple open-cell formula

`kpRankOneJacquetIntegrand` is the scalar evaluation of a smooth induced
function at \(g^{-1}u_i(t)w^{-1}q\), weighted by \(\theta(q^{-1})\).
Here \(g\) lifts a simple transposition, \(w\) lifts the reversal
permutation, and \(u_i\) is the corresponding upper root lift.

Let \(K\) be a compact open subgroup of the Whittaker subgroup that
contains the support of \(q\mapsto f(w^{-1}q)\). For \(t\ne0\), the
Gauss formula expresses the integrand using the translated variable
\(q'=u_{\operatorname{rev}(i)}(t^{-1})q\), the additive character
factor \(\psi(t^{-1})\), and the action of the Gauss diagonal on the
inducing space. If the root element belongs to \(K\), left invariance
of the measure identifies the integral over \(K\) with the full
open-cell integral. If the root element is outside \(K\), its left
translate of \(K\) misses the support. The integral is then zero.
This is the formula `setIntegral_kpRankOneJacquetIntegrand`.

The family of functions of \(t\) indexed by \(q\) is locally constant.
An open right stabilizer of \(f\) fixes its evaluations simultaneously
at every \(t\), and the Whittaker character has open kernel. On a
compact cutoff \(K\) this gives a finite range of functions of \(t\).
The lemma `setIntegral_integral_swap_of_locallyConstant` commutes
integration with the finite sum over the parameter fibers. For this
lemma the parameter set is compact and clopen, its measure is finite
on compact sets, and each family member indexed by that set is
integrable.

`setIntegral_integral_kpRankOneJacquetIntegrand` combines the integral
swap with the Gauss formula. Its hypotheses include absolute
integrability in \(t\) for each \(q\in K\) and vanishing measure of
\(\{0\}\) in \(F\). The right-hand side is a single integral in \(t\)
with the cutoff \(u_{\operatorname{rev}(i)}(t^{-1})\in K\).

## Provenance

The integral calculation is derived from the simple-root
Whittaker calculation in the proof of Lemma I.3.3 of Kazhdan and
Patterson, *Metaplectic forms* (1984), §I.3, printed pp. 80–83.
The proof uses the covered Gauss formula and the finite-fiber
integration identity on the truncated open cell.
