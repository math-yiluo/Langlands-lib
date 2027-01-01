# Counting torus points by the Frobenius determinant

`Langlands.GroupScheme.torusOrder` proves
[`TorusOrderStatement`](TorusOrderStatement.md) over an arbitrary finite
field $k$ with $q$ elements, for any finite Galois splitting extension
$K/k$. Write $m=[K:k]$, $X=X^*(T_K)$, and let $F$ be the integral action on
$X$ of the $q$-power automorphism of $K$.

## Rational points and equivariance

`TorusOrder.card_points` uses `GaloisPointComparison.rationalCoeffEquiv`
to pass to affine points. Evaluate all characters at the extension of such
a point to $K$. By `characterValue_galoisRepresentation_rationalBaseChangePoint`
the resulting homomorphism $\varphi:X\to K^\times$ satisfies
$\varphi(Fx)=\varphi(x)^q$. Characters separate points on the split torus,
and scalar extension is injective on points, so this construction is
injective. For surjectivity, iterate the displayed relation. The powers of
arithmetic Frobenius exhaust the Galois group, giving precisely the
equivariance required by
[`exists_rationalPoint_characterValue_eq_of_equivariant`](../Torus/EquivariantCharacterValueDescent.md).

## Counting the homomorphisms

The remaining argument is internal linear algebra and finite abelian
duality. In Lean, the group $K^\times$ in the preceding paragraph is
written additively via `Additive`. Put $D=q\,\mathrm{id}_X-F$. The lattice
$X$ is finite free by `TorusSurjectionIsogenySection.characterLattice_free_finite`.
As $F^m=1$, any $x$ killed by $D$ satisfies $x=q^m x$. Since $q^m>1$,
torsion freeness forces $x=0$. Thus the image of $D$ has full rank, and
$A=X/DX$ is finite.

`TorusOrder.card_equivariant` identifies the prescribed homomorphisms
with homomorphisms from $A$ via the universal property of the quotient.
In $A$ the relation $F x=q x$ gives $(q^m-1)A=0$. The field $K$ contains
enough roots of unity of order $q^m-1$, since all its units have power
$q^m-1$ equal to one. The exponent of $A$ divides that integer.
`TorusOrder.card_dual` now applies Mathlib's
`CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity` to obtain
$\#\operatorname{Hom}(A,K^\times)=\#A$. Finally,
`Submodule.natAbs_det_equiv` applied to the isomorphism from $X$ onto
the image of $D$ identifies $\#A$ with $|\det D|$.
