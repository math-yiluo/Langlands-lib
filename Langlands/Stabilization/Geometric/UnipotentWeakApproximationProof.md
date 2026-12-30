# Weak approximation in a product of local unipotent groups

`unipotentWeakApproximation` proves `UnipotentWeakApproximationStatement` for
any finite set $V$ of places of the number field $F$, including the empty set.

## Scalar approximation

Let $S$ consist of the finite places in $V$. The theorem
`denseRange_numberFieldFiniteCompletionDiagonal` gives density in the product
of all infinite completions and the finite completions indexed by $S$.
In `AtPlace.denseRange_diagonal`, the projection onto the places of $V$ is
continuous and surjective, since a tuple extends by zero at the omitted
infinite places. Its composite with the scalar diagonal has coordinates
$x\mapsto x$ under the structure maps $F\to F_v$.

## Affine coordinates and the rational diagonal

The field is perfect, so `perfectFieldUnipotentSplit` and
`splitUnipotentAffineSpaceStatement` identify the underlying scheme of $U$
with affine space over $F$. The proof uses only this scheme isomorphism.
As in `adelicUnipotentStrongApproximation`, passing to coordinate rings gives
an $F$-algebra isomorphism $E$ from the regular functions on $U$ to
$F[X_i\mid i\in J]$, with $J$ a lifted finite index type. At each completion,
`affinePointsAlgebraHomeomorph` and `AlgPoint.polynomialPointHomeomorph`
together with $E$ identify the regular-function evaluation topology with
the product topology on $F_v^J$.

Apply scalar density independently in each coordinate. Transposing the
coordinate and place indices gives a continuous surjection from
$\prod_{i\in J}\prod_{v\in V} F_v$ to $\prod_{v\in V} F_v^J$. Composing
with the inverse of the product homeomorphism gives a dense family in
$\prod_{v\in V}U(F_v)$.

For $z\in F^J$, evaluating at $z$ after $E$ defines an $F$-point of $U$.
Convert it to a rational scheme point by the inverse of `rationalCoeffEquiv`.
By `affinePointEvaluation_map`, the value of $E^{-1}(X_i)$ at the extension
of this point to $F_v$ is the image of $z_i$ in $F_v$. Thus every member of
the dense family lies in the image of the diagonal in the statement.
