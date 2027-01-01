# Smooth pure tensors for archimedean Levi groups

AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, §§1.7 and 2.5, uses the external product of the
representations of the general linear blocks and the residual factor.
Here is the smooth realization of that product derived from
`TensorRealization`. The results in `ClassicalForm.LeviSmooth` allow
any finite product chart $e:\prod_i G_i \simeq M$ of topological
groups, with real reductive structures $S_i$ and $R$ on the factors
and on $M$. For `IsHilbertBlockModel`, compose `LeviFactor.optionEquiv`
with the Levi chart and use `LeviFactor.rep` for the factor family.
The index `none` then gives the residual group.

Let $T$ realize the pullback of $\pi$ along $e$ as the Hilbert tensor
product of the $\tau_i$. The continuous multilinear map `tensor` takes
the smooth spaces of the $\tau_i$ into the smooth space of $\pi$.
Evaluation in the Hilbert space gives the original map (`tensor_val`).
Acting by $g$ is equivalent to acting by $(e^{-1}g)_i$ in each factor
(`tensor_action`). In particular the closure of the linear span of
these pure tensors for the topology of all Lie derivatives is the
whole smooth space (`dense_tensor`).

For continuity, `map_path` identifies the components of a
one-parameter subgroup under the inverse chart. Differentiation of
the multilinear map along these paths gives a sum over slots, with
the appropriate Lie derivative applied in just one slot at a time.
These updates are continuous on the product of the smooth spaces.
Thus `lift_family` constructs the continuous lift, and its Hilbert
values give multilinearity and equivariance. For density, each factor
has dense Harish-Chandra space, so the Hilbert closure of the span
contains every Hilbert pure tensor by continuity. It is therefore the
whole Hilbert space by `TensorRealization.eq_top_of_map_mem`.
Equivariance makes the span invariant, so `dense_of_invariant` gives
the asserted smooth density.

If $\pi$ and the $\tau_i$ are unitary, `contract` lifts the adjoint of
a one-slot Hilbert slice to a continuous linear map between smooth
spaces. Indeed, the slice intertwines the factor action with the action
of its embedded subgroup, and unitarity gives the adjoint intertwining
identity to which `transport` applies. On a pure tensor the contraction
with its other factors gives the selected vector times the product of
the squared norms of those factors. Hence when all entries are nonzero,
the tensor is smooth if and only if every entry is smooth (`smooth_iff`).
This hypothesis avoids any inference about the factors of a zero tensor.
