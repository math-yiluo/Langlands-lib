# Tensor decompositions on relative Lie algebra cohomology

For Lie modules $M,N$ and a vector space $F$, let $T_f:M→N$ be a family
of intertwiners depending linearly on $f∈F$. Postcomposition gives a
linear family `onCohomologyFamily` on relative cohomology for any fixed
subalgebra and degree. Its tensor map `onCohomologyTensor` sends
$[z]⊗f$ to $[T_f∘z]$.

Suppose $F$ has a finite basis $b_i$ and there are intertwining maps
$S_i:N→M$ with $S_i T_f$ equal to the $i$-th coordinate of $f$ times the
identity and $\sum_i T_{b_i}S_i$ equal to the identity. Then the tensor
map is bijective. Its inverse sends $[w]$ to $\sum_i [S_i∘w]⊗b_i$.
The two composite identities follow from the coefficient identities,
using the basis expansion on pure tensors for the first one.

For group or Lie actions commuting with the defining Lie actions on the
coefficients, the corresponding tensor transformation law for $T$ passes
to the cohomology map. The group case uses the factorwise action. The Lie
case uses the Leibniz rule. These identities follow on representatives
using the induced actions in `ZuckermanCohomology`, and extend by tensor
induction. This gives a criterion for commuting tensor products with
cohomology in the Zuckerman construction.
