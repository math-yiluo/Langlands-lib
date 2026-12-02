# Relative roots under Weil evaluation

Let \(l/k\) be a finite field extension, \(G\) an affine group of finite
type over \(l\), and \(H=R_{l/k}(G)\). For a split torus mapping to \(H\),
`mem_relativeRoots_weilEvaluatedTorus_iff` compares the relative roots
with those of the base-changed torus acting on \(G\) through evaluation.
This is the root comparison for the tori in Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), §9.11, Proposition 9.11.1(1).
The module derives the comparison from the tangent-space description
of relative roots.

The identity \(l\otimes_k k[\epsilon]\simeq l[\epsilon]\), with
\(\epsilon^2=0\), identifies the dual-number points of \(H\) and \(G\)
and commutes with reduction to the field. The point formula for Weil
evaluation identifies this map on the identity kernels with scalar
extension followed by the differential of evaluation. This gives
`weilLieEvaluation_bijective`.

The differential carries each weight space of the extended split torus
to the corresponding weight space in \(\operatorname{Lie}(G)\). For
preservation of nonzero weights, a nonzero vector over \(k\) extends to
a vector whose evaluated image is nonzero by the tangent-space
bijection. For reflection, a weight space that vanishes over \(k\)
also vanishes after base change. The split-torus weight decompositions
and surjectivity of the differential force the corresponding space
in \(\operatorname{Lie}(G)\) to vanish. Indeed, the projection onto
that space vanishes on the image of every source summand. Together with
the isomorphism on character lattices, this proves the root comparison.
