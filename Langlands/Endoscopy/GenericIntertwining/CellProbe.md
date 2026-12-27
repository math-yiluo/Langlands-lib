# A normalized flat test on the open Jacquet cell

This construction applies the open-cell method of `OpenCellComparisonProof`
to the scalar comparison for the Whittaker functional of AGIKMS v3,
§1.7 and Theorem 1.8.1. It uses the nonarchimedean compact picture.

`JacquetCell.Window` specifies a compact open nonempty set \(W\) in the
domain of the Jacquet integral. The character is trivial on \(W\) and
\(\dot w_{\rm long}^{-1}W\) lies in the compact subgroup \(K\).
The parabolic is closed and multiplication from the parabolic times
the domain, with the inverse long representative inserted, is an open
embedding. For a closed domain, a long representative in \(K\) and an
open character kernel, `ofCompact` uses the intersection of the domain
with \(K\) and the kernel. Haar measure gives \(0<\mu(W)<\infty\).

For \(\omega(v)\ne 0\) put \(v_*=(\mu(W)\omega(v))^{-1}v\). The
section `test` has value

\[
 f_z(p\dot w_{\rm long}^{-1}n)
 =\delta_P^{1/2}(p)\,\pi_z(\operatorname{pr}_M p)\,v_*
 \qquad(n\in W)
\]

and vanishes outside this set of products. The proof constructs a smooth
section at zero. Its support lies in a closed product of the parabolic
with a compact set. Smoothness of the inflated inducing action at zero,
the open kernel of the half modulus and the open embedding give local
constancy, which compactness and Iwasawa decomposition make uniform
under right translation. A flat lift exists by `Continues.lifts`.
Flatness fixes the values on the compact piece, covariance recovers
the parabolic action, and a zero persists by Iwasawa decomposition.
This proves the group formula `test_eval` at every parameter.

On the convergence region the source Jacquet integrand is
\(\mathbf 1_W\omega(v_*)\). The analytic identity theorem on the
connected continuation domain gives `test_one` throughout that domain.
With multiplicity one at zero, `Lift.JacquetLine.probeOfWindow` therefore
needs just \(C(z)\Omega^w_z(A_z f_z)=1\) on a set accumulating at an
interior parameter. The target evaluation, the geometric hypotheses
and both Jacquet continuations remain inputs.
