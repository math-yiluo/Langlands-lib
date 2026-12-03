# Equivariant torus lifts through smooth unipotent quotients

`EquivariantQuotientLift` records a homomorphism to a group scheme that
composes to a prescribed homomorphism to its quotient and commutes with the
actions on its source and target. A lift of a closed subgroup along a
separated morphism is itself a closed subgroup.

For a smooth surjective homomorphism of affine group schemes over a perfect
field of characteristic \(p>0\), assume the scheme-theoretic kernel is
connected and unipotent. Let a finite group \(\Theta\) act compatibly on the
quotient and its source. `IsTorus.nonempty_equivariantQuotientLift` lifts any
equivariant homomorphism from a torus when \(p\) is prime to \(|\Theta|\).
This includes lifting a stable torus subgroup of the quotient
isomorphically to a stable torus subgroup upstairs.

The proof first lifts the torus homomorphism using the split-unipotent
quotient theorem and splitness of smooth connected unipotent groups over a
perfect field. The action on homomorphisms precomposes with the inverse
source automorphism and postcomposes with the target automorphism. Each
translate of the initial lift is conjugate to it by a rational kernel
point, since these lifts have the same composite with the quotient.
The rational kernel points form a nilpotent group of \(p\)-power exponent.
The stable-orbit fixed point lemma gives a conjugate that commutes with
the actions. Conjugation by a kernel point preserves the prescribed
composite.

This is the positive-characteristic torus-lifting argument of Lemma
12.2.5 in Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
printed p. 442 (PDF p. 473).

- Source `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
  `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
