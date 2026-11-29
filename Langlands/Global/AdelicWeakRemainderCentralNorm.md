# Central norm invariance of the weak constant-term remainder

`WeakRemainderCentralNormStatement` supposes a function \(f\) transforms
by a unitary scalar under each translate by the positive split centre.
If \(w\) is its weak constant term along a standard parabolic, the
norm of \(f_Q-w\) is invariant under the same translations.

Every point of the canonical split centre comes from the positive
split component of the top parabolic. The proof uses the top Levi
isomorphism with the ambient group and the independence of the image
of a split component. For such a point, each normalized exponent
component in \(f_Q\) has the same central scalar as \(f\), by
`centralTranslate_exponentComponent`. Summing all the components
and summing the unitary components give the same covariance for
\(f_Q\) and \(w\). The central point commutes with the adelic
argument, so the right-translation identity gives the stated
left-translation identity for the norm.

`norm_eisensteinWeakRemainder_central` applies this to an imaginary
parameter of a pointwise meromorphic Eisenstein continuation. The
central factor comes from `centralTranslate_eisensteinContinuation`.
Its norm is one at an imaginary parameter by
`norm_truncationCentralFactor_imaginary`. The identification of \(w\)
as the weak constant term is an input.

In Delorme's cone estimate the same central factor acts on the full
and weak constant terms. This fact permits the estimate for their
difference to use Siegel growth at the identity in the ambient split
centre.

## Source

- P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023)
  109107, (4.3) and Proposition 4.1, pp. 16–17, and the proof of
  Lemma 5.3, pp. 19–20.
