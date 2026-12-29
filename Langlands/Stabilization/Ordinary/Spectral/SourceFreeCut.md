# Decomposition under exponential twists modulo torsion

Arthur, *A stable trace formula III. Proof of the main theorems*, §5,
pp. 63–65, reduces the local argument to fixed height and uses a scalar
identity for twisting at that height. The following variant keeps
heights together whenever their difference is torsion modulo the
periods. It uses only the twists obtained by exponentiating additive
real-valued maps on the torsion-free quotient.

Write \(B\) for `SourceFreeHeight C` and \(h\) for `sourceFreeClass C`.
By `sourceFreeProjection_finite`, each value of \(h\) corresponds to
finitely many classes modulo the periods. `sourceFreeCut` implements
multiplication by the indicator of \(h=a\) using `sourceHeightScale`.
The image under \(h\) of a test's support is finite. Evaluating pointwise
shows that summing the cuts over any finite set containing this image
recovers the original test.

For a distribution \(U\), let \(R_U\) denote `fullSourceRow C hα U`.
If \(f_a\) is supported on \(h=a\), `fullSourceRow_exp_of_support` gives
\[
 R_{U_\ell}(f_a) = \exp(i\ell(a)) R_U(f_a),
 \qquad \ell\colon B\to\mathbb R \text{ additive},
\]
where `sourceExpTwist` defines \(U_\ell\). Indeed the multiplier of the
test is constant on that fibre. If \(R_{U_\ell}(f)=0\) for every
\(\ell\), expansion of \(f\) by the cuts gives an identically zero finite
linear combination of the frequencies indexed by \(B\). Their independence
forces each \(R_U(f_a)\) to vanish. This is `fullSourceRow_freeCut_zero`.

Assume the span of the outside distributions is stable under these
exponential twists. Evaluation at a test in the spectral kernel vanishes
on the entire span, so the preceding argument applies to every outside
distribution. Thus the cuts belong to `sourceFreeComponent`, the spectral
kernel with the indicated support restriction. Summing them gives
`sourceSpectralTests_eq_iSup_free`. The result separates fibres over
\(B\) and leaves the individual height classes within each fibre together.
