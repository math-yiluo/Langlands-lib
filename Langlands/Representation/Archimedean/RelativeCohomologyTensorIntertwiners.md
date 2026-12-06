# Relative cochains with finite-dimensional tensor coefficients

For complex representations \(X,V,W\) of a group \(K\), with \(W\) finite-dimensional,
`Representation.intertwiningMapTensorRightEquiv` gives the linear equivalence

\[
\operatorname{Hom}_K(X,V\otimes W)
  \simeq \operatorname{Hom}_K(X\otimes W^*,V).
\]

It sends \(f\) to \(x\otimes\ell\mapsto (\operatorname{id}_V\otimes\ell)f(x)\).
The vector space equivalence is the tensor–Hom adjunction composed with
finite-dimensional biduality, as in the admissibility argument in
`RelativeCohomologyFiniteness`. Evaluating tensors uses the invariant pairing
between \(W\) and its contragredient \(W^*\). To recover equivariance of \(f\)
from equivariance on the right, one tests against every \(\ell\), each of which
is in the image of the dual action by any given \(k\in K\).

For a compatible Harish-Chandra pair and a weakly differentiable tensor
coefficient action, `tensorCochainsEquivTangentIntertwiners` composes that
adjunction with `cochainsEquivTangentIntertwiners`. Writing \(\mathfrak g\)
for the finite-dimensional Lie algebra and \(\mathfrak k\) for its compact Lie
subalgebra, the cochains in degree \(q\) are thus identified with

\[
\operatorname{Hom}_K\bigl(\bigwedge\nolimits^q(\mathfrak g/\mathfrak k)\otimes W^*,V\bigr).
\]
