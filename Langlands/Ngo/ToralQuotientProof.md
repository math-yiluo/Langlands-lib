# Finiteness of the toral Weyl quotient

`Langlands.Ngo.toralCoverFinite` proves `ToralCoverFiniteStatement` from
[ToralQuotient](ToralQuotient.md). Let \(R\) be a commutative ring and \(X\)
the finite free character lattice of a root datum \(P\) with finite Weyl group
\(W\). Write
\[
  A=\operatorname{Sym}_R(R\otimes_{\mathbb Z} X),\qquad B=A^W.
\]
Then \(A\) is a finite \(B\)-module and the quotient map
\(\operatorname{Spec} A\to\operatorname{Spec} B\) is finite.

## Proof

`toralAlgebra_finite` proves the module assertion with independent universes
for \(R\) and \(X\). The homomorphism `toralAction R P` defines a local
`MulSemiringAction` on \(A\). Every fixed element \(a\) belongs to
`toralInvariants R P` by definition, so \(a\) together with its fixedness proof
gives a preimage under \(B\hookrightarrow A\). This verifies `Algebra.IsInvariant`.
Mathlib's `Algebra.IsInvariant.isIntegral` uses the monic polynomial
\[
  \prod_{w\in W} (T-w\cdot a)
\]
for each \(a\in A\). Left multiplication permutes the factors, so the coefficients
lie in \(B\), and the identity factor makes the polynomial vanish at \(a\).
Thus \(A\) is integral over \(B\) without any division by \(|W|\).

Extending `Module.finBasis ℤ X` to \(R\) gives a finite basis of the tensor
product. `SymmetricAlgebra.equivMvPolynomial` identifies \(A\) with a polynomial
ring in finitely many variables. The inverse equivalence gives finite type over
\(R\) by surjectivity. The same generators suffice over \(B\), since the scalar
map factors through \(B\). Now `Algebra.IsIntegral.finite` gives module finiteness.

For the common universe of \(R\) and \(X\) in the scheme statement,
`(toralCover R P).left` is definitionally the spectrum map of the algebra map
\(B\to A\). `RingHom.finite_algebraMap` and `IsFinite.SpecMap_iff` translate
the module assertion to finiteness of this morphism.

## Source and scope

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §1.1, printed pp. 8–9, defines the base by Weyl invariants
and states finiteness of \(\pi\) on p. 9. The published PDF is
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
The argument above proves the finiteness assertion in split coordinates over
arbitrary commutative rings. It does not use the field characteristic bound
on p. 8 or address flatness or the étale locus.
