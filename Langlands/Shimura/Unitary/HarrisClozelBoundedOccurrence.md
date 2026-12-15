# Local occurrences inside a larger factor

`HasBoundedOccurrence π ι σ` means that there is a nonzero bounded linear
intertwiner from `σ` into `π` restricted along `ι`. An isometric intertwiner
from a nontrivial space gives such an occurrence. Postcomposition by an
isometric intertwiner preserves occurrence, as does conjugating the group
inclusion by an element of the ambient group.

## Origin and proof

Consider group maps $G \xrightarrow{κ} M \xrightarrow{ι} A$ where every
element of $A$ is a product of an element of $ι(M)$ and an element of its
centralizer. Suppose that $π$ and $σ$ are unitary on Hilbert spaces, that
$π$ has no proper nonzero closed invariant subspace and that $σ$ occurs
along $ι$. Then `HasBoundedOccurrence.inside` passes any occurrence of $ρ$
along $ι \circ κ$ into $σ$ along $κ$.

This adapts the adjoint argument of `RestrictedTensor.unitary_isotypy`.
For an intertwiner $D$ witnessing the given occurrence of $ρ$, compose
$D$ with the adjoint of each intertwiner $T$ from $σ$ to the restriction
of $π$. These composites intertwine the actions of $G$. If all vanish,
each vector in the image of $D$ is orthogonal to the ranges of all $T$.
Their span is dense by `RestrictedTensor.span_boundedIntertwiners_eq_top`,
contradicting nonvanishing of $D$. In `inside_subspace` take $σ$ to be the
restricted action on any nonzero closed $M$-stable subspace.
