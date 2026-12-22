# A multiplicity bound in a spectral window

Fix a compact open finite level $U$ and a `CountedDiscreteSpectrum`
for the canonical action. Write $B$ for its resolution at $U$, with
counting constants $C$ and $b$. The set `HeckeDiscrete.spectralWindow`
consists of the isotypic parts whose chosen irreducible copy contains
a unit vector in some $B(s)$ with $\lvert s\rvert\le M$.
For $M\ge 1$ and any finite subset $T$ of this set, `sum_mult_le` gives

$$
\sum_{a\in T}\operatorname{mult}(a)\ \le\ C\,2^b M^b .
$$

This is an internal consequence of `FixedSpectrum.count_orthonormal`
and the embedding defined in `HeckeFiniteMultiplicity`. The auxiliary
theorem `FixedSpectrum.count_multiplicities` works for any family of
irreducible copies with pairwise orthogonal isotypic parts and the
specified unit eigenvectors. For each member use the isometry at its
eigenvector to map an orthonormal basis of the multiplicity space into
the corresponding block. Its image lies in that member's isotypic part,
since every image vector is the value of an intertwiner. The union
indexed by the dependent sum is orthonormal even if several members use
the same block. The row count on this union is the desired sum.

For the canonical action, `TraceTerm.pairwise` applies by `part_model`.
Since each multiplicity is positive, finite subsets have uniformly
bounded cardinality. This proves `spectralWindow_finite`.

## Uniform support

For a set $A$ of isotypic parts and a Hecke bound, `HasSpectralBound`
assumes a single compact open finite level and a single $M\ge 1$ such
that every part in $A$ with nonzero character on any test of this bound
belongs to the spectral window. Restrict the finite window to $A$ to
obtain `exists_character_support`, one finite set outside which all
these characters vanish.

The eigenvalue bound in this hypothesis concerns the elliptic operator
of the chosen resolution. The passage from a fixed imaginary parameter
radius and the compact types in a Hecke bound to such an eigenvalue
bound requires a further argument.
