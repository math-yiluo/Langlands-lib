# Ordinary pinned action on the GL₂ cut complex

This is a calculation for the two-dimensional case of the twisted Aubert
comparison used in AGIKMS §5.4. It concerns the chain operator before
passing to the terminal quotient.

For `X` a `GLComplex` of degree two, `GLComplex.PlaneAction` requires the
ordinary pinned inverse transpose and the identity extension on the input
representation. Under these conditions `GLComplex.plane_op` proves that
the signed operator of `X.traceDiagram` fixes every vector in every degree.

* `twist_two_parabolic` computes the two off-diagonal entries of
  $\theta(g)g^{-1}$ using the signed antidiagonal matrix. Both vanish,
  so $g$ and $\theta(g)$ lie in the same left coset for every standard
  parabolic.
* At $g$, lift the value of an induced section to a vector $v$ through the
  Jacquet quotient. The augmentation of $\rho(g^{-1})v$ agrees with the
  section there. Parabolic covariance propagates the equality to
  $\theta(g)$. The intertwining law for the identity extension gives
  $\rho(\theta(g))=\rho(g)$, so the augmented section takes the same value
  at both points.
* There is only one simple root. Reflection fixes every cut and its
  orientation sign is one. Evaluation of the signed map on a lifted Jacquet
  value therefore applies only the input extension to the lift. The
  preceding equality of evaluations finishes the proof by extensionality.
