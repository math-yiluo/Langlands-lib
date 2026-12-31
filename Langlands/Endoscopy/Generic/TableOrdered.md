# Ordered orbital tests for a split in a packet table

`TableOrderedStatement` isolates a step of AGIKMS, Appendix D.3, pp. 183–185,
using the restriction convention of Remark 1.6.2 (3), pp. 22–23. Fix the
classical packet `X` and its Whittaker datum `w'`. The split `D` for
the given sign supplies the two ordered packets, the transfer and
the embedding `D.xi` over the table spectrum. The conclusion combines
two assertions.

* For each representation in `X`, every Whittaker functional is a scalar
  multiple of any given nonzero one (`X.AtMostOne w'`).
* A connected `Comparison X w' D` exists for the source and the tensor
  product of the factors.

`TableOrderedInputs` specifies sufficient local data over the same
characteristic-zero nonarchimedean local field.

* The three `TableChart`s identify the connected groups and measures,
  and specify restriction on the fibres of the packet labelling at `w'`
  and at the two distinguished factor data. At each place the involution
  is the identity outside the even orthogonal case. The source group and
  the product group are nonarchimedean.
* With one unitary additive character, take the three character germ
  models and an expansion for the tensor packet. The group actions on
  the individual Lie spaces are continuous and commute with scalars.
  Require `Orbital` on the source, `AtOrbit` at the selected source
  orbit and at every regular index of each factor with its specified
  Whittaker datum, invariant fibres for the three maps to finite
  coordinate spaces, and symmetry under the three chart involutions.
  In particular `AtOrbit` includes uniqueness up to scalar.
* The Weil data for the source and tensor pairings satisfy `Kottwitz`.
  The function `Δ` on source regular indices has value
  `normalizedNilpotentFactor forms.Δw forms.Δopp 1` at the selected index.
* For every triple of coordinates realizing the charts, require
  `TensorTests` with the indicated measures, self-dual pairings and
  orbital distributions. Use the transfer for `D.xi` to match the lifted
  source test with the lift of an arbitrary Schwartz–Bruhat test on
  `D.pos.G × D.neg.G`. The latter lift transports the joint test along
  the two factor charts and extends it by zero outside the product of
  the identity subgroups. If the test is written as a finite sum of
  tensors, matching applies to the entire lifted sum.

The statement is conditional on these data. It requires no separate
identity for projected rows of orbital integrals.
