# Commutants of finite orthogonal sums

Let a unitary Hilbert representation $\pi$ be the orthogonal sum of a finite
family of irreducible representations $\delta_a$. Let $s$ be a finite set of
ordered pairs of indices containing every pair $(a,b)$ for which $\delta_a$
and $\delta_b$ are equivalent. Then `IsOrthogonalSumOf.commutant_bound` gives

$$\dim_{\mathbb C}\operatorname{End}_G(\pi) \leq |s|$$

and finite dimensionality. Here endomorphisms are bounded complex linear
operators. Repeated summands are allowed.

This is a consequence of Hilbert space Schur theory. If $j_a$ denotes the
isometry for summand $a$, the linear map `summandEntry` takes $T$ in the
commutant to $j_b^* T j_a$. Each summand inherits unitarity from $\pi$.
The adjoint of the inclusion intertwines, so the entry intertwines too.
A nonzero entry gives a unitary equivalence by
`exists_linearIsometryEquiv_of_nonzero_boundedIntertwiner`. For equivalent
summands fix a continuous linear equivalence $e$ intertwining the actions and
a nonzero $x$ in the source. By `exists_eq_scalar_of_unitary_commute`,
$e^{-1}j_b^*Tj_a$ is scalar, hence determined by its matrix coefficient at
$(x,x)$. For inequivalent summands take the zero functional.

The map to $\mathbb C^s$ formed by these linear functionals is injective.
Indeed, an element in its kernel has zero entries on $s$, and the remaining
entries vanish by inequivalence. Expanding two arbitrary vectors by
surjectivity of the sum then gives zero for every matrix coefficient of $T$.

Taking all pairs proves `IsOrthogonalSumOf.finiteDimensional_commutant`.
For imaginary normalized induction of an irreducible unitary representation
in a real reductive group of inner type, `VoganPrincipalSeriesDecomposition`
provides a finite orthogonal sum and `isUnitary_normalizedInduction` provides
unitarity. Thus `ParabolicPair.finiteDimensional_commutant_normalizedInduction`
applies without a separate dimension hypothesis. A sharper bound in terms of
root data would require further information on the summands.
