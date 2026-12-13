# Holomorphic Schwartz preimages on finite central covers

`Langlands.Archimedean.holomorphicSchwartzPreimagesStatement` proves
`HolomorphicSchwartzPreimagesStatement`. It gives the compact-finite generator
and the holomorphic family of Schwartz preimage operators of Bernstein–Krötz,
*Smooth Fréchet globalizations of Harish-Chandra modules*, §11.3, Theorems
11.5–11.6, for every parabolic pair of a real reductive group of inner type
and every finite central cover, including the identity cover.

## A smooth quotient on the cover

The proof uses the covering group's own compact-finite vectors and Jacquet
module. It requires no embedding of the covering group into a linear group.
Fix an irreducible unitary representation with admissible compact action and a
Jacquet eigenquotient for a minimal pair. Write $c(v)(k)=J(\pi(k^{-1})v)$
for the compact Frobenius coefficient, where $J$ is the eigenquotient map.
Use probability Haar measure on the covering maximal compact subgroup.

Choose an adapted orthonormal basis. The estimate
`exists_rayleighTest_power_bound` of `CoverRayleighEnergy` supplies a power
$A=(1+\Delta)^m$ of the shifted positive Laplacian and $C>0$ such that
$\|v\|\le C\|c(Av)\|_2$ on the compact-finite vectors.
By `CoverRayleighWords`, $A$ commutes with the compact action and belongs to
the span of inverse compact words. Enumerating a finite support gives
$A=\sum_i a_i W(w_i)$. Move $A$ through $\pi(k^{-1})$ before expanding it.
The pointwise derivative identity then gives

$$
c(Av)=\sum_i a_i D_{w_i}c(v).
$$

Here $D$ denotes right differentiation. The equality passes to Haar classes
in `test_eq_sum`. Bounding each coordinate by the norm of the tuple yields

$$
\|v\|\le C\left(\sum_i |a_i|\right)
  \left(\sum_i \|D_{w_i}c(v)\|_2^2\right)^{1/2}.
$$

This is `exists_frobeniusCompactDerivative_bound`.
`surjective_frobeniusSmoothLift` now applies the criterion from
`CoverJacquetFrobeniusDerivativeLift`. That criterion factors through the
finite tuple of derivative tests and transfers the derivatives by Haar
integration by parts to produce a smooth lift. The target pair has zero
split part and full covering Levi, so its sections are determined by their
value at the identity. The argument works at the Hermitian dual exponent of
the eigenquotient without an imaginary-exponent assumption.

## Passage from a minimal refinement

For the given parabolic pair $P$, choose a minimal refinement and restrict
the finite cover to the zero Levi. The compact subgroup of this restriction
is exactly the inducing compact subgroup. Thus the admissible unitary data
supply the irreducible unitary Hilbert representation used above. Inner type
passes to the zero Levi by `leviGroup_isInnerType` and `zeroLevi_isInnerType`.
The refinement gives a minimal pair there, so
`nonempty_coverJacquetEigenquotient` supplies the requisite eigenquotient.
Apply smooth surjectivity with the full pair of this Levi.

Finally `hasHolomorphicSchwartzPreimages_of_frobeniusSurjection` transports
the inducing action along the compact Levi identification and applies the
Levi quotient theorem. Compact Haar splitting gives the lift on compact
pictures for induction in stages. The resulting quotient transfers the
minimal-pair generator and preimage operators, including joint continuity,
weak holomorphy and the integrated action identity. This proves
`ParabolicPair.hasHolomorphicSchwartzPreimages` and hence the stated theorem.
