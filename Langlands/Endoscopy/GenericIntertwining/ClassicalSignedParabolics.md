# Signed coordinates for every parabolic with a standard Levi

`ArthurNormalization.SignedParabolics std A level i` requires a faithful
matrix frame and the `SignedChamber` property at the level of $i$ for
every parabolic in `parabolicsWithLevi std (std i).M`. In particular
`SignedChamber.complement` then gives the sign rule for nonzero restricted
coroots at each such parabolic. This is an internal consequence of the
classification of Levi transporters and the calculation of standard
nilradical weights.

## Transport into standard position

Write $M_i,P_i$ for the standard Levi and parabolic at $i$. By definition
of the parabolic set there are $j,g$ with $gM_jg^{-1}=M_i$ and
$gP_jg^{-1}=Q$. By stability of the connected subgroup under conjugation,
$g^{-1}$ carries the connected Levi at $i$ to that at $j$.
`SignedParabolics.of_classifies` applies `Frame.Classifies` in this
direction. In the frame, $g^{-1}$ is the matrix of a relative signed
permutation times the matrix of some $m$ in the connected Levi at $i$.
Hence $g^{-1}m^{-1}$ has the prescribed signed matrix. As $m\in M_i\subseteq Q$,
conjugation by $g^{-1}m^{-1}$ takes $Q$ to $P_j$. The standard level at $j$
and the computation of the nilradical weights at $P_j$ now witness the
transported alternative of `SignedChamber`.

## Classical models

* `splitBC_signedParabolics` and `unitary_signedParabolics` use `BC.classification`
  and `Unitary.classification`, respectively. Their geometry theorems give
  faithfulness and standard levels. The standard weights are computed by
  `splitBC_nilradicalWeights` and `unitary_nilradicalWeights`.
* `even_signedParabolics` and `full_signedParabolics` use `Even.classifies`
  and `Even.fullClassifies` in coordinates split by a specified square root
  of the discriminant. They use the two conclusions of `evenNilradicalWeights`
  and the corresponding `Even.geometry` and `Even.fullGeometry`. For the full
  orthogonal group the parabolics use a proof of `Even.FullParabolicStatement`.
  Stability of the special subgroup follows from `conj_mem_special_iff`.
  In the connected models the frame's connected subgroup is the entire group.
