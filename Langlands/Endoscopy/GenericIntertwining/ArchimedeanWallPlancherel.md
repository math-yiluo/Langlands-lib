# From the unnormalized identities to a regular fiber

This is a conditional specialization for the same-Levi operators in
AGIKMS, arXiv:2410.13504v3, Appendix A.6 p. 151. Fix a `WallSpectrum`
\(D\), transverse families \(A,B\) of unnormalized intertwiners in
opposite directions and a wall coordinate \(a\). `Plancherel D A B a`
means that on a punctured neighborhood of \(a\) both compositions
are multiplication by \(1/D.\mathrm{density}(z)\), using the explicit
product over the graded Weil blocks. `AdjointAlong A B a` asserts
adjointness for the induced Hilbert pairings at \(z=a+it\) for all
sufficiently small nonzero real \(t\).

`Plancherel.inverse` deduces both inverse identities for the scaled
families on a punctured neighborhood using `WallSpectrum.cancel`.
At imaginary \(a\), `Plancherel.specialize` also uses adjointness,
unitary inducing data, continuous parameters and pole bounds on all
smooth sections. The scale factors are conjugate along the vertical
approach, so `specialize_smooth` provides inverse isometries at \(a\)
and regularity of the normalized families there.

For a continuous linear functional \(\pi:E\to\mathbb C\) with
\(\pi(v)=1\), suppose two full families \(J,K\) with continuous inducing
parameters have the same pictures as \(A,B\) above the punctured
neighborhood. `Plancherel.extend` constructs full families that agree
with the Arthur multiples of \(J,K\) away from \(\pi^{-1}(a)\).
Both are continuous as operators on smooth sections and preserve Hilbert
norms at every point of this fiber. There all scalar tests in all fixed
pictures are analytic in the parameter. Both compositions are identities
above a neighborhood of \(a\). The proof uses the isometries along the
vertical approach and applies `SpecialValue.extend` twice with the
affine lifts \(t+(z-a)v\). This argument takes the unnormalized identities
and the agreement of pictures as hypotheses.
