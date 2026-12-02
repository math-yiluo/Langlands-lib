# Normalization of a model with smooth generic fibre over a DVR

Let \(p:X\to\operatorname{Spec}R\) be flat and locally of finite type over a
discrete valuation ring, with \(X\) reduced and its generic fibre smooth.
Write \(\nu:X^\nu\to X\) for the absolute normalization and \(\widehat R\)
for the completion of \(R\) at its maximal ideal. In the definition of
\(\nu\), the argument `hX` gives finiteness of the irreducible components of
each quasi-compact open. This holds here because \(X\) is locally Noetherian.

`normalizationDvrCompletionChart` identifies the preimage of an affine open
\(U=\operatorname{Spec}A\) under \(X^\nu_{\widehat R}\to X^\nu\to X\)
with
\[
\operatorname{Spec}\bigl(\overline{B}\bigr),\qquad
B=\widehat R\otimes_R A,
\]
where \(\overline{B}\) is the integral closure of \(B\) in its total ring
of fractions. The proof also gives finiteness of \(\nu\) and normality of
\(X^\nu_{\widehat R}\). These are the normalization and base-change steps
in the proof of the Stacks Project, *Semistable Reduction*, Lemma 8.2
(version `ed88ff78`, pp. 33–34), using *Resolution of Surfaces*, Lemma 11.6
(pp. 31–32). [Stacks 0C2T](https://stacks.math.columbia.edu/tag/0C2T), [Stacks 0BG9](https://stacks.math.columbia.edu/tag/0BG9).

On \(U\), flatness, finite type and smoothness of the generic fibre give the
corresponding properties of \(A\). Its generic fibre is integrally closed,
so normalizing \(A\) inside the generic fibre gives the same algebra
\(\overline A\) as normalizing in its total ring of fractions. The affine
finiteness theorem for the former algebra makes the latter finite over
\(A\). The restriction of \(\nu\) over \(U\) is the map on spectra induced by
\(A\to\overline A\). Finiteness is local on the target, giving
`isFinite_normalization_of_smoothGenericFibre_dvr`. A pullback with any
specified fraction field can supply the smoothness hypothesis by
`smooth_genericFibre_of_isPullback`.

The same comparison of integral closures applies to \(B\), whose generic
fibre stays smooth after extension to \(\operatorname{Frac}\widehat R\).
Tensor associativity, symmetry and `integralClosureDvrCompletionEquiv`
then give the ring isomorphism
\(\overline A\otimes_R\widehat R\simeq\overline B\).
Pulling the affine normalization chart back along
\(\operatorname{Spec}\widehat R\to\operatorname{Spec}R\) and taking the
spectrum of this ring isomorphism gives the displayed chart.

Flatness embeds \(B\) into its smooth, reduced generic fibre. Since \(B\)
is also Noetherian, it has finitely many minimal primes. Its integral
closure in the total ring of fractions is therefore a normal ring. The
charts cover \(X^\nu_{\widehat R}\), so their normality proves
`isNormal_pullback_normalization_dvrCompletion`.
