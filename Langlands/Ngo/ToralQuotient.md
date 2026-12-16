# Toral coordinates, the split quotient and its discriminant

The module `Langlands.Ngo.ToralQuotient` uses the namespace `Langlands.Ngo`.
Its source is Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS **111** (2010), §1.1, pp. 8–9, and §1.10, p. 20, through
Lemma 1.10.1. The published PDF has literature ID
`ngo-2010-fundamental-lemma-published` and SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

## Split coordinates

For a split torus with full character lattice \(X\), evaluation of characters
identifies a tangent vector at the identity over an algebra \(A\) with an
additive map \(X\to A\). Indeed its value on \(x\) is the coefficient of
\(\epsilon\) in \(1+\epsilon a_x\), where \(\epsilon^2=0\). Multiplication of
characters adds these coefficients. Thus the polynomial algebra in these
coordinates is
\[
  \texttt{toralAlgebra}\ R\ X=\operatorname{Sym}_R(R\otimes_{\mathbb Z}X).
\]
`toralLinear R x` is the generator corresponding to \(1\otimes x\). Using all
of \(X\) retains the central directions even when the roots span a proper
subspace after rationalization. `toralMap` extends integral linear maps in the
same direction as the map on characters. `toralAlgHom_ext` proves that the
images of the `toralLinear` generators determine an algebra map, by tensor
induction and the universal property of the symmetric algebra.

For `P : RootDatum ι X Y`, `toralAction R P` uses the weight action of
`P.weylGroup` on characters. The identity and composition laws follow on the
generators. A polynomial belongs to `toralInvariants R P` if each Weyl element
fixes it in the polynomial ring. This condition works over finite fields where
evaluation on rational points alone can lose polynomial information.

For a finite root index type, `rootDiscriminant R P` belongs to this subalgebra.
The proof permutes the factors by `P.weylGroupToPerm`. Its image in the full
algebra is \(\prod_{i\in\iota}d\alpha_i\) by `rootDiscriminant_val`, including
both members of each opposite pair. The empty product is one.

## Schemes and the finiteness statement

`toralSpace R X` and `toralBase R P` are the spectra over \(\operatorname{Spec} R\)
of the full and invariant algebras. `toralCover R P` is induced by the inclusion.
`toralRegular R P` is the principal open of the discriminant on the base.
The scheme definitions take \(X\) and \(R\) in a common universe. The algebra
constructions allow their universes to differ.

`ToralCoverFiniteStatement` states module finiteness of the full algebra over
the invariants and finiteness of the corresponding scheme map. This isolates the
finite part of the assertion on p. 9. It allows every commutative ring, requires
\(X\) finite free over \(\mathbb Z\) and assumes finiteness of the Weyl group.
The generality comes from the finite group orbit polynomial of each element
and finite generation of the full algebra. The module states this result
without proving it. Ngô assumes characteristic zero or \(p>2h\) on p. 8.
Flatness, étaleness off the discriminant, reducedness of the divisor and the
comparison with the group scheme Lie algebra are separate assertions.

`Langlands.Algebra.HarishChandra.ChevalleyRestrictionStatement` concerns
homogeneous lifts on a Cartan dual over an algebraically closed field of
characteristic zero and tests invariance by adjoint derivations. For Ngô's
Theorem 1.1.1 the other side of the restriction map must use polynomial
functions on the group scheme Lie algebra invariant under the adjoint group
action, and restriction must be an algebra isomorphism. This module only
constructs the toral side.
